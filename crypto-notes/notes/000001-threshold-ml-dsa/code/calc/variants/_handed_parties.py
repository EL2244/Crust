"""The holders of ideas/test-hidden/handed-nonces.md as parties that take messages. Most tests have a name, by which a play can drop them. This file has the store and the pool."""
from functools import wraps

from _handed_ring import *
from _inputs_kit import Net, Party, Refused, rising, step, xor


def sized(x, shape):
    if not isinstance(x, np.ndarray) or x.shape != shape:
        raise Refused("fields")
    return x


DONE, ENDED = 10, 11      # a pool after step 9, and after a refusal


def under(x, p): return 0 <= min(np.ravel(x)) and max(np.ravel(x)) < p


def ends(run):
    """A refusal of any kind, also of the fields, ends the pool or closes the list that the message names."""
    @wraps(run)
    def outer(s, **m):
        out = run(s, **m)
        if out is None:
            s.end(m.get("pid"), m.get("lid"))
        return out
    return outer


def held(where, name, why="held"):
    if name not in where:
        raise Refused(why)
    return where[name]


def blocks(pr):
    """The sets outside which the pieces are held."""
    every = range(1, pr["N"] + 1)
    return [tuple(j for j in every if j not in t) for t in pr["teams"]] if pr["teams"] else FANO if pr["kind"] == "plane" else list(combinations(every, pr["f"]))


def allowed(pr, A): return len(A) == pr["n"] and rising(A) and set(A) <= set(range(1, pr["N"] + 1)) and not any(set(A) <= set(U) for U in blocks(pr))
def lag(j, among, p): return weight(tuple(sorted(set(among) - {j})), j, 0, p)
def at(poly, j, p): return sum(c * j**t for t, c in enumerate(poly)) % p


class Store(Party):
    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.R, s.id, s.lie, s.keys, s.sus, s.beside, s.count, s.copy = j, net.R, net.rng.bytes(16), {}, {}, {}, {}, {}, {}
        s.wipe()

    def does(s, rule):
        """For rules that form a value. Cheaters form values as honest parties do, unless a play says otherwise."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def wipe(s): s.bytes, s.salt, s.runs, s.pools, s.frames, s.items, s.lists = {}, None, {}, {}, {}, {}, {}

    @step()
    def restart(s):
        s.wipe()
        if not s.does("memory only"):
            s.items = {x: dict(v, mark="free") for x, v in s.copy.items()}
        if not s.does("counts last"):
            s.count = {}
        return True

    @step("pr")
    def describe(s, pr):
        N, T, f, M, teams = pr["N"], pr["T"], pr["f"], pr["M"], pr["teams"]
        if N > 17:
            raise Refused("fields")
        s.need(majority=2 * f + 1 <= T <= N and (pr["A"] or T <= len(M) and rising(M) and set(M) <= set(range(1, N + 1))), meet=pr["A"] or 2 * T - len(M) > f,
               teams=f < pr["n"] < N and (not teams or len(teams) == pr["n"] and all(teams) and sorted(sum(teams, ())) == list(range(1, N + 1)) and (pr["n"] == f + 1 or pr["kind"] == "wide")), row=pr["level"] == s.net.level, own_shells=pr.get("Q", s.R.Q) == s.R.Q,
               least_approvers=pr["T0"] is None or f < pr["T0"] <= T)
        return True

    def born(s, kid, pr, mine, rec): s.keys[kid] = dict(pr=pr, pieces=mine, rec=rec, cert=False, parts={})      # the output of the ideal key generation

    @step("kid")
    def certify(s, kid):
        held(s.keys, kid)["cert"] = True
        return True

    @step("pr", "pairs")
    def on_pairs(s, pr, pairs):
        """The start of a set-up under the description pr, on the seeds of pairs of a key."""
        key = held(s.keys, pairs)
        s.need(certified=key["cert"], pairs_description=key["pr"] == pr)
        return True

    @step("kid", "su")
    def setup(s, kid, su):
        """Stores the output of a run of the engine's set-up beside a key."""
        key = held(s.keys, kid)
        s.need(setup_f=su["f"] == key["pr"]["f"], setup_holders=su["ids"] == key["pr"]["ids"], own_pairs=su["pairs"] in (None, kid))
        if kid in s.beside and s.does("new setup drops"):
            s.wipe()
        s.sus[su["name"]], s.beside[kid] = su, su["name"]
        return True

    def part(s, kid, A):
        key = s.keys[kid]
        if A not in key["parts"]:
            key["parts"][A] = s.net.shape(sum((6 // len(set(A) - set(U)) * x for U, x in key["pieces"] if s.j not in U), np.zeros((s.R.l + s.R.k, s.R.D), np.int64)).tobytes())
        if key["parts"][A] is None:
            raise Refused("key check")
        return key["parts"][A]

    def src(s, su, make, use, label, owner): return [(U, make(use, k, su, U, *label)) for U, k in s.sus[su]["seeds"].items() if owner not in U]
    def point(s, su, p, n, use, *label, owner=None): return sum(weight(U, 0, s.j, p) * x for U, x in s.src(su, lambda *y: draw(p, n, *y), use, label, owner)) % p
    def value(s, su, p, n, use, *label): return sum(x for _, x in s.src(su, lambda *y: draw(p, n, *y), use, label, s.j)) % p
    def lanes(s, su, count, use, *label, owner): return [sum(weight(U, -1 - t, s.j, s.R.pp) * x % s.R.pp for U, x in s.src(su, s.R.crt, use, label, owner)) % s.R.pp for t in range(count)]
    def pair(s, su, l): return held(s.sus[su]["pair"], (min(s.j, l), max(s.j, l)))
    def pad(s, su, among, p, n, use, *label): return sum((1 if s.j < l else -1) * draw(p, n, use, s.pair(su, l), su, (min(s.j, l), max(s.j, l)), *label) for l in set(among) - {s.j}) % p
    def mask(s, su, kinds, K, use, *label): return {y: sum(x for _, x in s.src(su, lambda *z: pieces(m, c * K, *z), use, label + (s.j, y), s.j)) for y, (m, c) in kinds.items()}


class Preparer(Store):
    def turn(s, pid, now, rule, then):
        """Each step has a mark of its own, and the pointer to the next step never moves back. So a step that runs again makes no later step due again."""
        st = held(s.pools, pid)
        again = now in st["ran"]
        if not s.corrupt and (st["at"] == ENDED or not again and st["at"] != now):
            raise Refused("order")
        st["ran"].add(now)
        s.need(**{rule: not again})
        st["at"] = max(st["at"], then)
        return st

    def enter(s, st, x, kinds, K, use, label):
        mask = s.mask(st["su"], kinds, K, use, label)
        v = {y: obj(x[y]).ravel() - 2**31 * (y == "u") + mask[y] for y in kinds}
        if not s.corrupt and not s.fits(st, v, kinds, K):
            raise Refused("fit")
        return v

    def fits(s, st, v, kinds, K): return all(max(abs(sized(v[y], (c * K,)))) < 2**(bits(m, st["pr"]["N"], st["pr"]["f"], 43) - 1) for y, (m, c) in kinds.items())

    def spots(s, st, i, v, kinds, K, use, label, p):
        src = lambda y: s.src(st["su"], lambda *z: pieces(kinds[y][0], kinds[y][1] * K, *z), use, (label, i, y), i)
        return {y: (v[y] + 2**31 * (y == "u") - sum(weight(U, 0, s.j, p) * x for U, x in src(y))) % p for y in kinds if p == P0 or y in "kha"}

    def kinds(s, st): return dict(u=(31, st["K"])) | ({} if st["frame"] else s.R.early[1])

    @step("run", "kid")
    def draw_bytes(s, run, kid):
        key = held(s.keys, kid)
        s.need(certified=key["cert"])
        s.bytes[run] = kid, held(s.beside, kid), Hs("fresh", s.fresh(64), size=32)
        return s.bytes[run][2]

    @step("run", "A", "K", "salts", "M?", "frame?", "file?", "su?")
    def form_name(s, run, A, K, salts, M=None, frame=None, file=None, su=None):
        """Steps 1 and 2."""
        kid, own, mine = held(s.bytes, run)
        if s.does("bytes once"):
            del s.bytes[run]
        pr, j, su = s.keys[kid]["pr"], s.j, own if su is None or s.does("own setup") else held(s.sus, su)["name"]
        s.need(option_fields=(pr["A"] or M is None) and (pr["G"] or frame is None) and (file is None) != pr["C"], names_set=not pr["A"] or bool(M))
        named = (M or ()) if pr["A"] else None
        if pr["A"]:
            s.need(set_size=len(named) == pr["T"], set_form=rising(named) and set(named) <= set(range(1, pr["N"] + 1)))
        M = named if pr["A"] else pr["M"]
        if j not in M and not s.corrupt or len(salts) != len(M) or not set(A) <= set(M):
            raise Refused("fields")
        s.need(allowed=allowed(pr, A), pool_size=1 <= K <= pr["K"], own_bytes=lambda: salts[M.index(j)] == mine)
        names, attempts = s.count.get(kid, (0, 0))
        s.need(cap=attempts + K <= pr["cap"], cap_names=names < pr["names"])
        fr = held(s.frames, frame) if frame else None
        if fr:
            s.need(frame_key=(fr["kid"], fr["su"]) == (kid, su), frame_A=fr["A"] == A, frame_set=fr["named"] == named)
        pid = Hs("pool", kid, su, A, K, salts, named if s.does("pid set") else None, frame if s.does("pid frame") else bool(frame), file if s.does("pid file") else None)
        if s.pools.get(pid, dict(at=DONE))["at"] < DONE and not s.corrupt:
            raise Refused("order")
        s.need(marks_last=pid not in s.pools)      # each step runs once for a name, also after the end of its pool
        s.count[kid] = names + 1, attempts + K
        once = lambda x: tuple(dict.fromkeys(x))      # weights, pads and keepers read each member once
        st = s.pools[pid] = dict(kid=kid, su=su, pr=pr, A=A, K=K, M=once(M), named=named, frame=fr, file=file, keep=once(M[:len(M) - pr["T"] + pr["f"] + 1]), at=3, ran=set(), pid=pid)
        if j not in A:
            return dict(pid=pid)
        st["p"] = s.part(kid, A)
        st["x"] = s.lie.get("early", lambda x: x)(dict(u=obj(s.net.rng.integers(2**32, size=K))) | ({} if fr else {y: st["p"][y].copy() for y in s.R.early[1]}))
        st["early"] = dict(v=s.enter(st, st["x"], s.kinds(st), 1, "early", pid), hat=None if fr else (st["p"]["share"] - sum(x for _, x in s.src(su, s.R.crt, "share", (pid, j), j))) % s.R.pp)
        return dict(pid=pid, early=st["early"])

    @ends
    @step("pid", "early")
    def products(s, pid, early):
        st, R, j, P = s.turn(pid, 3, "products_once", 4), s.R, s.j, s.R.P
        su, A, M, kinds = st["su"], st["A"], st["M"], s.kinds(st)
        if tuple(early) != A or any(e["v"].keys() != kinds.keys() or (e["hat"] is not None if st["frame"] else sized(e["hat"], (R.n1,)) is None) for e in early.values()):
            raise Refused("fields")
        s.need(residues=st["frame"] or all(under(e["hat"], R.pp) for e in early.values()), early_lengths=all(s.fits(st, early[i]["v"], kinds, 1) for i in A), own_early=j not in A or same(early[j], st["early"]))
        lst = st["lst"] = Hs("list", 1, pid, early)
        st["list"], st["e0"] = early, {i: s.spots(st, i, early[i]["v"], kinds, 1, "early", pid, P0) for i in A}
        st["toss"], terms = s.point(su, P0, 1, "toss", lst)[0], {}
        if not st["frame"]:
            e1, L, pads = {i: s.spots(st, i, early[i]["v"], kinds, 1, "early", pid, P) for i in A}, lag(j, M, P), s.does("padded products")
            st["kap"], st["H"] = {i: e1[i]["k"] for i in A}, sum(e1[i]["h"] for i in A) % P
            st |= {y: {g: s.point(su, P, 4, "lasting", pid, y, g) for g in st["keep"]} for y in ("lam", "r", "one")}
            st["rho"] = {(g, i): s.point(su, P, 4 * R.h, "lasting", pid, "rho", g, i).reshape(R.h, 4) for g in st["keep"] for i in A}
            terms = {(g, i): (L * (st["kap"][i][:, None] * st["lam"][g] - v) + pads * s.pad(su, M, P, 4 * R.h, "product", lst, g, i).reshape(R.h, 4)) % P for (g, i), v in st["rho"].items()}
            terms |= {(g, 0): (L * (R.mul(st["lam"][g], st["r"][g]) - st["one"][g]) + pads * s.pad(su, M, P, 4, "product", lst, g, 0)) % P for g in st["keep"]}
        return dict(toss=st["toss"], terms=terms)

    @ends
    @step("pid", "poly", "e", "shift?")
    def latents(s, pid, poly, e, shift=None):
        st, R, j, P = s.turn(pid, 4, "latents_once", 5), s.R, s.j, s.R.P
        su, A, M, K, f, rng = st["su"], st["A"], st["M"], st["K"], st["pr"]["f"], s.net.rng
        s.need(first_degree=len(poly) == f + 1, first_form=under(poly, P0), first_point=at(poly, j, P0) == st["toss"])
        if e.keys() != (set() if st["frame"] else {(g, i) for g in st["keep"] for i in A + (0,)}) or any(sized(v, (R.h, 4) if i else (4,)) is None for (g, i), v in e.items()):
            raise Refused("fields")
        s.need(residues=all(under(v, P) for v in e.values()))
        tr = Hs("turn", 1, st["lst"], poly)
        d4, out = Hs("d4", tr, e), dict(terms={})
        st |= dict(tr1=tr, d4=d4, e=e, shift=shift if shift and not s.does("own shift") else {i: [int.from_bytes(Hs("shift", tr, k, i, size=4), "big") for k in range(K)] for i in A})
        if not st["frame"]:
            st["gam"] = {(g, i): draw(P, 4 * R.h, "gamma", d4, g, i).reshape(R.h, 4) for g, i in st["rho"]}
            st["y"] = {g: (st["r"][g] + sum(st["gam"][g, i].T @ st["kap"][i] for i in A)) % P for g in st["keep"]}
            out["terms"] = {(g, t): (basis(M, j, P, f + 1)[t] * st["y"][g] + s.does("padded y") * s.pad(su, M, P, 4, "coefficient", d4, g, t)) % P for g in st["keep"] for t in range(f + 1)}
        if j in A:
            x, sh = st["x"], st["shift"][j]
            rank = [(int(u) + t) % 2**32 for u, t in zip(x["u"], sh)]
            l, bound = list(map(R.shell, rank)), st["pr"].get("Q", R.Q)
            st["shell"] = l
            a = np.array([R.latent(rng, t) for t in l])
            big = [4 * r * (START[t] - 1 - r) + 1 for t, r in zip(l, rank)]
            x |= dict(a=obj(a).ravel(), w=obj([(int(u) + t) >> 32 for u, t in zip(x["u"], sh)]), e=obj([int(t == y) for t in l for y in range(1, 16)]), s=obj([three(4 * (bound[t] - int(v @ v)) + 1) for t, v in zip(l, a)]).ravel(),
                      t=obj([isqrt(b) & ~1 for b in big]), tt=obj([three(b - (isqrt(b) & ~1)**2) for b in big]).ravel())
            st["a"], x = a, s.lie.get("late", lambda x: x)(dict(x))
            v, mask = s.enter(st, x, R.late, K, "late", d4), s.value(su, P0, 2 * R.levels(K, not st["frame"]) + 1, "late", d4, j, "folding")
            first = Hs("fold", pid, j, d4, st["early"]["v"], v)
            out |= dict(late=v, fold=obj(fold(*R.claim({y: x[y] for y in s.kinds(st) | R.late} | dict(last=mask[-1]), sh, draw(P0, R.h + 2 + 18 * K, "fold", first), bound), first, mask)))
            st["late"] = out["late"], out["fold"]
            s.net.truth[pid, j, "a"] = s.net.truth.get((pid, j, "a"), []) + [x["a"]]
        return out

    @ends
    @step("pid", "late", "folds", "polys")
    def verdict(s, pid, late, folds, polys):
        st, R, j, P = s.turn(pid, 5, "verdict_once", 6), s.R, s.j, s.R.P
        su, A, M, K, f, fr = st["su"], st["A"], st["M"], st["K"], st["pr"]["f"], st["frame"]
        count = 2 * R.levels(K, not fr) + 1
        if tuple(late) != A or tuple(folds) != A or tuple(polys) != (() if fr else st["keep"]) or any(v.keys() != R.late.keys() for v in late.values()) or any(sized(v, (count,)) is None for v in folds.values()) or any(sized(x, (4,)) is None for v in polys.values() for x in v):
            raise Refused("fields")
        s.need(residues=all(under(v, P0) for v in folds.values()) and all(under(x, P) for v in polys.values() for x in v), late_lengths=all(s.fits(st, late[i], R.late, K) for i in A), own_late=j not in A or same((late[j], folds[j]), st["late"]),
               y_degree=all(len(v) == f + 1 for v in polys.values()), y_point=all((at(v, j, P) == st["y"][g]).all() for g, v in polys.items()))
        pd = st["pd"] = Hs("view", st["d4"], late, folds, polys)
        delta = 0
        for i, w in zip(A, draw(P0, len(A), "view", pd)):
            first, mask = Hs("fold", pid, i, st["d4"], st["list"][i]["v"], late[i]), s.point(su, P0, count, "late", st["d4"], i, "folding", owner=i)
            x = st["e0"][i] | s.spots(st, i, late[i], R.late, K, "late", st["d4"], P0) | dict(last=mask[-1])
            delta += w * fold(*R.claim(x, st["shift"][i], draw(P0, R.h + 2 + 18 * K, "fold", first), st["pr"].get("Q", R.Q)), first, mask, list(folds[i]))
        st["pa"] = {i: s.spots(st, i, late[i], R.late, K, "late", st["d4"], P)["a"].reshape(K, R.D) for i in A}
        term = {v: [(lag(j, M, P0) * s.point(su, P0, 1, "blind", pd, P0, v) * delta + s.pad(su, M, P0, 1, "verdict", pd, P0, v)) % P0] for v in M}
        if not fr:
            st["mac"] = {y: (v + st["e"][y]) % P for y, v in st["rho"].items()}
            dot = lambda u, v: sum(R.mul(x, y) for x, y in zip(u, v)) % P
            other = sum(R.mul(draw(P, 4, "view", pd, g), (st["one"][g] + st["e"][g, 0] + sum(dot(st["gam"][g, i], st["mac"][g, i]) for i in A) - R.mul(polys[g][0], st["lam"][g])) % P) for g in st["keep"]) % P
            for v in M:
                term[v].append((lag(j, M, P) * R.mul(s.point(su, P, 4, "blind", pd, P, v), other) + s.pad(su, M, P, 4, "verdict", pd, P, v)) % P)
        st |= dict(mine=term.get(j, term[M[0]]), toss=s.point(su, P0, 1, "toss", pd)[0])
        return dict(toss=st["toss"], terms={v: x for v, x in term.items() if v != j or not s.does("own term")})

    @ends
    @step("pid", "sums", "poly", "tr?")
    def ready(s, pid, sums, poly, tr=None):
        st, R, j, P = s.turn(pid, 6, "ready_once", 7 if s.j in held(s.pools, pid)["A"] else 9), s.R, s.j, s.R.P
        su, A, K, pr, pd = st["su"], st["A"], st["K"], st["pr"], st["pd"]
        if len(sums) != len(st["mine"]):
            raise Refused("fields")
        s.need(residues=all(under(x, p) for x, p in zip(sums, (P0, P))), check=not ((sized(sums[0], (1,)) + st["mine"][0]) % P0).any(), products=len(sums) == 1 or not ((sized(sums[1], (4,)) + st["mine"][1]) % P).any(),
               second_degree=len(poly) == pr["f"] + 1, second_form=under(poly, P0), second_point=at(poly, j, P0) == st["toss"])
        tr = st["tr2"] = tr if tr and not s.does("own toss") else Hs("turn", 2, pd, poly)
        count, place = pr["T"] - pr["f"], lambda k: k if s.does("fresh m") else 0
        st["void"] = [s.does("void") and any(R.rotation(tr, k, i)[1] for i in A) for k in range(K)]
        if not st["frame"]:
            st["frame"] = {y: st[y] for y in ("kid", "su", "A", "named", "kap", "mac", "lam", "H")} | dict(pd=pd, sigma=[sum(x) % R.pp for x in zip(*(s.lanes(su, count, "share", pid, i, owner=i) for i in A))])
            if pr["G"]:
                s.frames[pd] = st["frame"]
        st["h"] = [None if st["void"][k] else {i: R.apply(R.rotation(tr, k, i)[0], st["pa"][i][k]) for i in A} for k in range(K)]
        st["m"] = [[sum(x) % R.pp for x in zip(*(s.lanes(su, count, "class", pd, i, place(k), owner=i) for i in A))] for k in range(K)]
        st["own m"] = [sum(x for _, x in s.src(su, R.crt, "class", (pd, j, place(k)), j)) % R.pp for k in range(K)] if j in A else None
        return True

    def cover(s, st, i, sd): return draw(2**s.R.cell, s.R.n2 * st["K"], "commit", st["pid"], i, sd, "pad").reshape(st["K"], -1)
    def tag(s, st, ct, i, l): return Hs("tag", s.pair(st["su"], l if i == s.j else i), st["su"], ct, *((i, l) if s.does("tag ends") else ()), size=32)

    @ends
    @step("pid")
    def commit(s, pid):
        st, R = s.turn(pid, 7, "commit_once", 8), s.R
        rho, cells, flags, Y, a = s.keys[st["kid"]]["rec"]["rho"], [], [], [], held(st, "a")
        for k in range(st["K"]):
            y = None if st["void"][k] else R.nonce(s.net.rng, st["p"], a[k], R.rotation(st["tr2"], k, s.j)[0], -st["own m"][k] % R.p1)
            image = np.zeros(R.n2, np.int64) if y is None else (R.image(rho, y[:R.n1]) + y[R.n1:]) % Q
            flags.append(int((image == Q - 1).any() or k in s.net.flag))
            cells.append(image // ((Q - 1) >> R.cell) * (1 - flags[-1]))
            Y.append(None if y is None else (y[:R.n1] + st["own m"][k]) % R.p2)
            s.net.truth[pid, k, s.j] = s.net.truth.get((pid, k, s.j), []) + [y]
        if s.keeps("erase latents"):
            del st["a"], st["x"]["a"]
        st |= dict(sd=s.fresh(48), flags=flags)
        st["cm"] = Hs("commit", pid, s.j, st["sd"])
        return dict(Y=Y, cm=st["cm"], flags=flags, cells=(np.array(cells) + s.cover(st, s.j, st["sd"])) % 2**R.cell)

    def content(s, st, cms, flags, sums):
        if tuple(cms) != st["A"] or tuple(flags) != st["A"] or any(len(x) != st["K"] for x in flags.values()) or sized(sums, (st["K"], s.R.n2)) is None:
            raise Refused("fields")
        s.need(residues=under(sums, 2**s.R.cell) and all(under(x, 2) for x in flags.values()))
        return Hs("content", st["tr2"], cms, flags, Hs("sum", st["pid"], sums))

    @ends
    @step("pid", "cms", "flags", "sums")
    def open(s, pid, cms, flags, sums):
        st = s.turn(pid, 8, "bind_once", 9)
        ct = s.content(st, cms, flags, sums)
        s.need(own_cm=cms[s.j] == st["cm"], own_flags=flags[s.j] == st["flags"])
        st["ct"] = ct
        return dict(sd=st["sd"], tags={l: s.tag(st, ct, s.j, l) for l in st["M"] if l != s.j})

    @ends
    @step("pid", "cms", "flags", "sums", "sds", "tags")
    def take(s, pid, cms, flags, sums, sds, tags):
        st, R = s.turn(pid, 9, "take_once", DONE), s.R
        A, ct, wide = st["A"], s.content(st, cms, flags, sums), (Q - 1) >> R.cell
        if tuple(sds) != A or set(tags) != set(A) - {s.j}:
            raise Refused("fields")
        s.need(bound=s.j not in A or ct == st["ct"], opens=all(cms[i] == Hs("commit", pid, i, sds[i]) for i in A), tags=all(x == s.tag(st, ct, i, s.j) for i, x in tags.items()))
        opened = (sums - sum(s.cover(st, i, sds[i]) for i in A)) % 2**R.cell
        free = [k for k in range(st["K"]) if not st["void"][k] and not any(flags[i][k] for i in A) and st["m"][k] is not None]      # a spent attempt has no points left
        for k in free:
            s.items[pid, k] = s.copy[pid, k] = dict(kind="attempt", kid=st["kid"], named=st["named"], mark="free", frame=st["frame"], file=st["file"], h=st["h"][k], m=st["m"][k],
                                                    w=(wide * opened[k] + len(A) * wide // 2) % Q, da=Hs("attempt", ct, k))
        return free

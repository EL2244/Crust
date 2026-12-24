"""Pingo's signers for packed_responses_inputs.py. Coins, toss, scores and proofs are ideal: a coin says whether an attempt lies in the window,
a cheater may force it there by a false proof, and the key of a keeper shows once all honest signers have answered on one view with true proofs."""
from _packed_parties import *


class Signer(Holder):
    @step("gid")
    def salt(s, gid):
        s.key(gid, (False, True))
        s.states[gid, "name"] = dict(salt=s.fresh())
        return s.states[gid, "name"]["salt"]

    @step("gid", "S", "K", "salts", "workers", "file")
    def start(s, gid, S, K, salts, workers, file):
        k, r = s.key(gid, (False, True))
        must((gid, "name") in s.states and 1 <= K <= r["K"] and s.members(k, S, r["T"]) and s.i in S and salts[S.index(s.i)] == s.states.pop((gid, "name"))["salt"] and (len(file) == 8 if r["file"] else file == b""))
        if r["teams"]:
            must(len(workers) == 2)
            s.need(one_from_each_team=all(s.works(k, W) for W in workers), workers_inside_S=all(set(W) <= set(S) for W in workers))
        else:
            must(not workers)
            workers = [W for W in sets(S, r["n"]) if s.works(k, W)][:2]
        pid = H("pool", gid, S, K, salts, workers if s.uses("pid names the worker sets") else 0, H(file) if s.uses("pid names the file") else 0)
        s.states[pid, "roots"] = dict(gid=gid, S=S, K=K, workers=workers, file=file)
        return pid

    @step("pid", "W?")
    def roots(s, pid, W=None):
        must((pid, "roots") in s.states)
        x = s.lists[pid] = s.states.pop((pid, "roots")) | dict(done=set(), ct={})
        k = s.keys[x["gid"]]
        W = x["workers"][0] if s.keeps("the first active set opens") or not W else W
        return s.mask(k, W, x["S"], pid) if s.i in W else True

    def pool(s, pid, b, at):
        must(pid in s.lists and (b, at) not in s.lists[pid]["done"])
        x = s.lists[pid]
        x["done"].add((b, at))
        return s.keys[x["gid"]], x, tuple(x["workers"][b % 2])

    def label(s, pid, b): return pid, b if s.uses("class names the block") else 0

    @step("pid", "b")
    def commit(s, pid, b):
        k, x, A = s.pool(pid, b, 5)
        must(s.i in A)
        tk, sd = s.fresh(), s.fresh(48)
        made = [s.draw(k, x["S"], s.label(pid, b), j, tk) for j in range(x["K"])]
        y = s.states[pid, b] = dict(tk=tk, sd=sd, cm=H("commit", k["gid"], s.i, sd), K=x["K"], W=A, y=[m[0] for m in made], e=tuple(m[2] for m in made))
        return dict(cm=y["cm"], draws=y["e"], sw=(np.array([m[1] for m in made]) + pad(k, s.i, sd, x["K"])) % k["ring"].mod)

    def content(s, k, x, pid, b, A, mu, V, cms, draws, digest):
        must(len(cms) == len(draws) == len(A) and all(len(e) == x["K"] and all(1 <= v <= 1024 for v in e) for e in draws) and s.members(k, V, k["row"]["T0"]) and set(V) <= set(x["S"]))
        return H("content", pid, b, mu, V, cms, draws if s.uses("ct names the numbers") else 0, digest)

    def gate(s, k, j, i, ct): return s.net.F(k["pair"][j if i == s.i else i], "gate", ct, j, i)

    @step("pid", "b", "msg", "V", "cms", "draws", "total")
    def reveal(s, pid, b, msg, V, cms, draws, total):
        k, x, A = s.pool(pid, b, 6)
        mu = k["ring"].mu(k["pub"], msg)
        ct = s.content(k, x, pid, b, A, mu, V, cms, draws, H(total))
        must((s.corrupt or s.i not in V or s.approved(k["gid"], x["S"], msg)) and (s.i in V or s.i in A))
        x["ct"][b] = ct, draws
        keepers = A[:k["row"]["f"] + 1]
        if s.i not in A:
            return {i: s.gate(k, s.i, i, ct) for i in keepers}
        must((pid, b) in s.states)
        y = s.states[pid, b]
        must(cms[A.index(s.i)] == y["cm"])
        s.need(own_numbers_in_Pingo=draws[A.index(s.i)] == y["e"])
        y.update(mu=mu, msg=msg, cms=cms, total=total)
        return xor(s.sends(y), flow(48, "cover", ct, s.i, [s.gate(k, j, s.i, ct) for j in V if j not in A])) if s.i in keepers else s.sends(y)

    @step("pid", "b", "sds", "file?")
    def score(s, pid, b, sds, file=None):
        k, x, A = s.pool(pid, b, 7)
        y = s.states.get((pid, b), {})
        must("mu" in y and len(sds) == len(A) and all(H("commit", k["gid"], l, sd) == cm for l, sd, cm in zip(A, sds, y["cms"])))
        file = x["file"] if s.keeps("kept file in Pingo") or file is None else file
        y["picks"] = [k["ring"].pick(k["pub"], y["mu"], w, len(A), None, file) for w in y["total"] - sum(pad(k, l, sd, y["K"]) for l, sd in zip(A, sds))]
        return True

    @step("pid", "b", "j", "tilde", "lie", "helper?")
    def answer(s, pid, b, j, tilde, lie, helper=None):
        """helper holds mu, V, digests and numbers for an idle helper, which has not bound the block."""
        k, x, A = s.pool(pid, b, 9)
        ring, S, keepers = k["ring"], x["S"], A[:k["row"]["f"] + 1]
        if b not in x["ct"]:
            must(helper and s.i not in A and s.i not in helper["V"])
            x["ct"][b] = s.content(k, x, pid, b, A, **helper), helper["draws"]
        ct, draws = x["ct"][b]
        must(0 <= j < x["K"] and (lie or window(k["row"], pid, b, j)))
        vw, c, out = H("view", ct, j, tilde, lie), ring.challenge(tilde), {}
        call, toward = (vw, 0), lambda l, i: flow(32, "toward", l, i, vw)
        point = s.point(k, S, A, [s.label(pid, b)] * len(A), j, [e[j] for e in draws], c, pid)
        if s.i in A:
            y = s.states.pop((pid, b), {})
            must("picks" in y and y["picks"][j] and y["picks"][j][0] == tilde)
            share = s.share(k, A)
            out["high"] = y["y"][j][1] + ring.times(c, share[1]) + s.masks(k, A, ring.p2, "high-mask", vw)
            s.log(call, A, True, (y["tk"], j), c, share, ring, msg=y["msg"], tilde=tilde, S=S, under=(k["gid"], S))
            if not s.corrupt and isinstance(ring, Forms):
                s.net.sent[call]["true"] = not lie
        if s.i in keepers:
            seeds = list(s.seeds(k, S).values())
            xi = flow(32, "key", vw, s.i, seeds)
            s.net.rule(seeds, xi)
            if not lie:
                s.net.rule([toward(l, s.i) for l in S if l not in s.net.C], xi)
            s.net.memo[vw, s.i] = xi
            out["high"] = out["high"] + ring.stream(xi, ring.p2, ring.d, "lock") * s.uses("a keeper locks its high part")
            point = (point + ring.stream(xi, ring.p1, len(point), "cover") * s.uses("a keeper covers its point")) % ring.p1
            out["seeds"] = {}
            for l in set(S) - set(keepers):
                seed = s.lock(k, l, s.i, call)
                out["seeds"][l] = xor(seed, flow(32, "pad", xi, l)) if s.uses("lock seeds travel under the key") else seed
                s.net.rule((out["seeds"][l], xi), seed)
        else:
            point = s.locked(k, point, keepers if s.uses("one cover for each keeper") else keepers[:1], call)
        s.net.listed.setdefault(call, set()).add(s.i)
        return out | dict(point=point, toward=[toward(s.i, i) for i in keepers], **({"high": out["high"] % ring.p2} if "high" in out else {}))


def window(r, pid, b, j): return number(1000, "window", pid, b, j) < 1000 * r["p"]

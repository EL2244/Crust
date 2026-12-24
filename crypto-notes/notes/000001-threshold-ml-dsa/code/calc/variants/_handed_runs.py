"""The coordinator for _handed_signers.py. It carries all messages, holds no secret, and a play may change each message through lie(step, party, message)."""
from _handed_signers import *


class Run:
    def __init__(r, n, lie=None): r.n, r.R, r.lie, r.sent, r.got = n, n.R, lie or (lambda step, j, m: m), defaultdict(dict), defaultdict(dict)

    def ask(r, step, among, make):
        """Sends make(j) to each party. Gives the replies, or None if a party refused."""
        for j in among:
            m = r.sent[step][j] = r.lie(step, j, make(j))
            r.got[step][j] = getattr(r.n.p[j], step)(**m)
        out = {j: r.got[step][j] for j in among}
        return None if None in out.values() else out


def through(points, count, p=P0):
    """The coefficients of the polynomial through these points."""
    among = tuple(points)
    return [sum(basis(among, j, p, len(among))[t] * points[j] for j in among) % p for t in range(count)]


class Pool(Run):
    STEPS = "form_name products latents verdict ready commit open take".split()

    def __init__(r, n, kid, A, K, M=None, frame=None, lie=None, shadow=(), **more):
        """shadow: cheaters that are no preparers. They read all messages and form their points."""
        super().__init__(n, lie)
        r.kid, r.A, r.K, r.pr, r.frame, r.free = kid, A, K, n.key[kid]["pr"], frame, None
        r.M, r.more = M or r.pr["M"] or tuple(n.p), more | (dict(M=M) if M and r.pr["A"] else {}) | (dict(frame=frame.pd) if frame else {})
        r.all = r.M + shadow

    def run(r, last="take", first="form_name"):
        for x in r.STEPS[r.STEPS.index(first):r.STEPS.index(last) + 1]:
            if not getattr(r, x)():
                return None
        return r

    def total(r, step, key, p): return {y: sum(r.got[step][j][key][y] for j in r.M) % p for y in r.got[step][r.M[0]][key]}
    def toss(r, step): return through({j: r.got[step][j]["toss"] for j in r.M[:r.pr["f"] + 1]}, r.pr["f"] + 1)
    def of(r, step, key): return {i: r.got[step][i][key] for i in r.A}

    def form_name(r):
        r.n.runs += 1
        b = r.ask("draw_bytes", r.all, lambda j: dict(run=r.n.runs, kid=r.kid))
        out = b and r.ask("form_name", r.all, lambda j: dict(run=r.n.runs, A=r.A, K=r.K, salts=[b[l] for l in r.M], **r.more))
        r.pid = out and {j: o["pid"] for j, o in out.items()}
        return out

    def products(r): return r.ask("products", r.all, lambda j: dict(pid=r.pid[j], early=r.of("form_name", "early")))
    def latents(r): return r.ask("latents", r.all, lambda j: dict(pid=r.pid[j], poly=r.toss("products"), e=r.total("products", "terms", r.R.P)))

    def verdict(r):
        y = r.total("latents", "terms", r.R.P)
        polys = {g: [y[g, t] for t in range(r.pr["f"] + 1)] for g, t in y}
        return r.ask("verdict", r.all, lambda j: dict(pid=r.pid[j], late=r.of("latents", "late"), folds=r.of("latents", "fold"), polys=polys))

    def toward(r, v): return [sum(r.got["verdict"][j]["terms"][v if v in r.M else r.M[j == r.M[0]]][x] for j in r.M if j != v) % p for x, p in enumerate((P0, r.R.P)[:1 + (not r.frame)])]

    def ready(r):
        out = r.ask("ready", r.all, lambda j: dict(pid=r.pid[j], sums=r.toward(j), poly=r.toss("verdict")))
        r.pd = out and r.n.p[r.M[0]].pools[r.pid[r.M[0]]]["pd"]      # a public digest, which the coordinator can form
        r.hat = r.frame.hat if r.frame else sum(e["hat"] for e in r.of("form_name", "early").values()) % r.R.pp
        return out

    def commit(r): return r.ask("commit", r.A, lambda j: dict(pid=r.pid[j]))
    def bound(r, j): return dict(pid=r.pid[j], cms=r.of("commit", "cm"), flags=r.of("commit", "flags"), sums=sum(r.of("commit", "cells").values()) % 2**r.R.cell)
    def open(r): return r.ask("open", r.A, r.bound)

    def take(r, among=None):
        among = among or r.all
        out = r.ask("take", among, lambda j: r.bound(j) | dict(sds=r.of("open", "sd"), tags={i: r.got["open"][i]["tags"].get(j) for i in r.A if i != j}))
        if out:
            j = among[-1]
            r.free = [(r.pid[j], k) for k in out[j]]
            for x in r.free:
                r.n.item[x] = dict(w=r.n.p[j].items[x]["w"], hat=r.hat, Y=sum(0 if y[x[1]] is None else y[x[1]] for y in r.of("commit", "Y").values()) % r.R.p2, file=r.more.get("file"), A=r.A)
        return out


class Sign(Run):
    """One list. opened holds (position, z less the public shift, c, true verdict bit), and shown the honest points as the coordinator read them, whether or not their locks opened."""

    def __init__(r, n, kid, S, msg, pos, coin, form=3, lie=None, approve=True, keys=None, **more):
        super().__init__(n, lie)
        r.kid, r.S, r.msg, r.pos, r.coin, r.form, r.more, r.keys, r.rec = kid, tuple(sorted(set(S))), msg, pos, coin, form, more, keys, n.key[kid]
        r.named, r.opened, r.shown, r.sig, r.at, r.pk, r.D, r.key, r.keep, r.bit, r.rest, r.early = S, [], [], None, None, {}, {}, {}, {}, {}, {}, {}
        r.mu = more.get("mu") or message_hash(r.rec["pk"], b"", msg)
        approve and n.approved.add((kid, b"", msg))

    def has(r, rule): return rule not in r.n.drop

    def start(r):
        out = r.ask("list", r.S, lambda j: dict(kid=r.kid, S=r.named, ctx=b"", msg=r.msg, coin=r.coin, pos=r.pos, form=r.form, **r.more))
        if out:
            r.lid = {j: o["d"] for j, o in out.items()}
            r.d = r.d1 = r.lid[r.S[-1]]
            r.reply = r.kappa = list(sum(o["term"] for o in out.values()) % P0)
            r.I, r.next, r.step, r.ch = range(0), 0, 2, None
        return out

    def go(r, count, reply=None, again=False, **more):
        """One request: the reply to the last round, and a number of further positions. again: a second reply to the last round."""
        if again:
            r.d, r.reply, r.I, r.next, r.step, r.ch = r.old
        r.old, R, reply = (r.d, r.reply, r.I, r.next, r.step, r.ch and dict(r.ch)), r.R, r.reply if reply is None else reply
        r.kappa, J = reply if r.step == 2 else r.kappa, range(r.next, min(r.next + count, len(r.pos)))
        item = lambda i: r.n.item[r.pos[i][0]]
        r.pk |= more.get("picks") or {i: choose(R, r.rec, r.mu, item(i)["w"], r.kappa, r.d1, i, more.get("file") or item(i)["file"]) for i in J}
        out = r.ask("next", r.S, lambda j: dict(lid=r.lid[j], n=r.step, reply=reply, count=len(J), **more))
        if not out:
            return None
        r.d = Hs("step", r.d, reply, len(J), [(r.pk[i]["ct"], r.pk[i]["plus"]) for i in J] if r.has("d picks") else None)
        if r.I:
            r.release(out, more.get("keepers") if not r.has("own keepers") else None)
        r.reply = [int(sum(o["mask"][i] for o in out.values()) % R.P) for i in J]
        r.D |= dict(zip(J, r.reply))
        r.I, r.next, r.step = J, J.stop, r.step + 1
        return out

    def release(r, out, keepers):
        R, S, size = r.R, r.S, 8 * -(-r.R.n1 // (r.rec["pr"]["T"] - r.rec["pr"]["f"]))
        r.one = len({r.n.p[j].lists[r.lid[j]]["d"] for j in S}) == 1      # all signers hold one digest, so the pads cancel
        r.ch = r.ch or {l: Hs("chain", r.lid[l], l, sum(o["xi"][l][0] for o in out.values()) % P0 * r.has("coin key")) for l in S}
        kit = r.first = r.pos[r.I[0]][1]      # the kit whose keys lock this Release
        four = [j for j in S if r.sent["list"][j]["form"] == 4]      # each body is read in the form that its sender was told
        for g in out[S[-1]]["keep"]:
            r.keep[g], c = sum(o["keep"][g] for o in out.values()) % R.P, r.n.p[g]
            key = c.value(c.items[kit]["su"], R.P, 4, "keeper", kit, g) if c.corrupt else r.keys("keeper", r.I[0], g, r.keep[g]) if r.keys else r.keep[g]
            r.ch[g] = Hs("chain", r.ch[g], list(key)) if r.has("keeper key") else r.ch[g]
        for i in r.I:
            outer = {j: Hs("body", r.d, i, r.ch[j], size=32 * len(S) + size + 8) for j in S}
            text = {j: xor(out[j]["body"][i], outer[j][:len(out[j]["body"][i])]) for j in S}
            summed = {l: sum(int.from_bytes(text[j][32 * t:32 * t + 32], "big") for j in S) % P0 for t, l in enumerate(S)}
            key = r.key[i] = {l: r.keys("accept", i, l, v) if r.keys else v for l, v in summed.items()}
            lock, r.bit[i] = {j: Hs("lock", r.d, i, j, key[j], size=size + 8) for j in S}, r.n.truth[r.pos[i][1]][R.index(r.D[i], r.n.level)]
            r.early[i] = {j: xor(text[j][32 * len(S):], lock[j][:size]) for j in S if j not in four}
            if not four:
                r.finish(i, r.early[i])
            elif all(text[j][32 * len(S):] == lock[j][:8] for j in four):
                r.at, r.rest[i] = i if r.at is None else r.at, {j: xor(lock[j][8:], outer[j][32 * len(S) + 8:]) for j in four}
            r.ch = {j: Hs("chain", r.ch[j], summed[j] * r.has("reject key")) for j in S}

    def finish(r, i, got):
        """Reads the lanes and adds what the coordinator kept. The sum is short only where the locks have opened."""
        R, S, a, pk, lanes = r.R, r.S, r.n.item[r.pos[i][0]], r.pk[i], r.rec["pr"]["T"] - r.rec["pr"]["f"]
        r.shown += [(r.pos[i][0], j, got[j]) for j in S if j not in r.n.C]
        pts = {j: np.frombuffer(got[j], np.int64) % R.pp for j in S}
        x = np.stack([sum(weight(tuple(u for u in S if u != j), j, -1 - t, R.pp) * pts[j] % R.pp for j in S) % R.pp for t in range(lanes)], 1).ravel()[:R.n1]
        z = (x + R.times(pk["c"], a["hat"]) + a["Y"] * R.p1 * pow(R.p1, -1, R.p2) + pk["plus"] + R.pp // 2) % R.pp - R.pp // 2
        if all(np.frombuffer(got[j], np.int64).max() < R.pp and np.frombuffer(got[j], np.int64).min() >= 0 for j in S):
            r.opened.append((i, z - pk["plus"], pk["c"], r.bit[i]))
            r.at = i if r.at is None else r.at
            r.sig = r.sig or R.combine(r.rec, pk, z)

    def show(r, i=None, key=None):
        """Shows each signer a key of position i. In four rounds the points come back."""
        i = r.at if i is None else i
        out = r.ask("show", r.S, lambda j: dict(lid=r.lid[j], i=i, key=r.key[i][j] if key is None else key))
        if out and len(r.early[i]) < len(out):
            r.finish(i, r.early[i] | {j: xor(o["point"], r.rest[i][j]) if r.has("streams") and i in r.rest else o["point"] for j, o in out.items() if j not in r.early[i]})
        return out

    def run(r, count=1, ahead=True, false=None):
        """The honest order of requests. false(reply, step) changes a reply. At the end the signers are shown a pass, and settle tells all preparers to spend what was used."""
        ok = r.start()
        while ok and r.at is None and (r.I or r.next < len(r.pos)):
            ok = r.go(count * (ahead or not r.I), false and false(r.reply, r.step))
        if r.at is not None:
            r.show()
        return r

    def settle(r):
        names = [x for y in r.pos for x in y] + [r.coin]
        [r.n.p[j].spend(items=[x for x in names if r.at is None or r.n.p[r.S[-1]].items.get(x, {}).get("mark") != "free"]) for j in r.n.p]
        return r

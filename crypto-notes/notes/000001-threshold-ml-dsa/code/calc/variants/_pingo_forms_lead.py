"""The coordinator, the cheaters and the judges of pingo_forms_inputs.py."""
from _pingo_forms_engine import relay, true_coins
from _pingo_forms_signer import *


class Cheat(Signer):
    """A corrupt signer. how names the way in which it proves a score that it did not draw."""

    how = None

    def entries(s, x, b, k, pub):
        y, shift = s.y, (pub["o"] - x["o"][k] + s.y.mod // 2) % s.y.mod - s.y.mod // 2
        if not shift:
            return super().entries(x, b, k, pub)
        e = super().entries(x | dict(n={k: x["n"][k] + shift}), b, k, pub)
        if s.how == "long":
            e[y.place["gap_rest"]] = pub["tol"]**2 - e[y.place["gap"]][0]**2
        return e

    def aim(s, b, k):
        """A direction picked after the toss, along the challenge. Gives the new score."""
        x = s.state[b]
        kc = np.append(x["kc"][k].astype(float), (s.bound**2 - x["kc"][k] @ x["kc"][k])**0.5)
        O = twist(s.tr, b, k, s.i)[1]
        hat = -O.T @ kc / np.linalg.norm(kc)
        x["a"][k], x["n"][k] = np.rint(NORM * hat), s.draw(s.net.rng, s.theta(x["kc"][k], x["radius"][k] * O @ hat))
        x["o"][k] = (x["n"][k] - s.view.rho(s.i, b, k)) % s.y.mod
        return x["o"][k]


class Lead(Signer):
    """The coordinator, with the stores of the cheaters. Of an honest signer it reads only tr and whose proofs the signer takes whole, which public values fix. The judges read all states, and some plays call them to pick an attempt."""

    def __init__(s, net, key, S, corrupt=(), second=(), how=None):
        super().__init__(net, "coordinator", True)
        d, record, stores = key
        s.read(d, record)
        s.have, s.seeds, s.C, s.who = np.zeros(len(s.masks), bool), np.zeros((len(s.masks), 32), np.uint8), tuple(corrupt), {}
        for i in S:
            s.who[i] = p = (Cheat if i in corrupt else Signer)(net, i, i in corrupt)
            p.build, p.how = int(i in second), how
            p.load(description=d, record=record, number=i, seeds=stores[i])
        for c in corrupt:
            own = s.masks >> c - 1 & 1 == 0
            s.have[own], s.seeds[own] = True, np.frombuffer(stores[c], np.uint8).reshape(-1, 32)
        s.S, s.good = S, [i for i in S if i not in corrupt]

    def knows(s, g): return bool(s.have[s.masks & mask_of(g) == 0].all())

    def pool(s, sizes, names=None, form=None, told={}, until=None):
        """told: other sizes for some signers. Gives True if all are ready."""
        S, who, more = s.S, s.who, {x: v for x, v in dict(names=names, form=form).items() if v}
        strings = [who[i].join(kid=s.kid, S=S, sizes=told.get(i, sizes), caller=([S], 64, 64), **more) for i in S]
        if None in strings or None in [who[i].start(strings=strings) for i in S]:
            return False
        s.lay(S, sizes, names, form)
        s.look(strings)
        if s.net.real:
            d = relay(dict(enumerate((who[i] for i in S), 1)), sum(sizes), len(s.turns[0]), s.d["chain"], far(s.d, s.y))
            if d is None:
                return False
            s.coins = in_order(s.net, numbers(s.net, sizes), d)
            s.net.coin |= {(s.pid, at): c for at, c in true_coins(s, numbers(s.net, sizes), far(s.d, s.y)).items()}  # for the judges
        s.entries_ = [who[i].roots() for i in S]
        if None in s.entries_ or until == "roots":
            return None not in s.entries_
        s.coins = s.coins if s.net.real else engine(s.net, s.pid)
        s.listed(s.entries_)
        points = [who[i].toss(entries=s.entries_) for i in S]
        s.trs = {i: who[i].ready(coefficients=through(list(enumerate(points, 1))[:s.f + 1])) for i in S} if None not in points else {0: None}
        s.tr = s.trs.get(s.good[0])
        return None not in s.trs.values()

    def scored(s, b, ctx=b"", msg=b"m", pair=None, until=None, skip=()):
        """A block up to its scores. pair: a copy in the request. skip: idle signers that are never asked."""
        A, S, who = s.turns[b], s.S, s.who
        sent = {i: who[i].commit(block=b) for i in set(A)}
        if None in sent.values() or until == "commit":
            return sent
        digests, total = [sent[i][0] for i in A], ml.pack(sum(unpack(sent[i][1], 10) for i in A) % 1024, 10)
        digest, mu = H("sum", s.pid, b, total), hashed(s.pk, *(pair or (ctx, msg)))
        got = {i: who[i].reveal(block=b, digests=digests, total=total if i in A else digest, approval=(s.kid, S, i, ctx, msg), **({"pair": pair} if pair else {})) for i in S if i not in skip}
        if None in got.values():
            return None
        ct = H("content", s.tr, b, mu, digests, digest)
        for i in set(A[:s.f + 1]):
            for j in set(S) - set(A):
                got[i] = xor(got[i], H("cover", ct, j, i, who[i].gate(ct, j, i) if i in s.C else got.get(j, {}).get(i, b""), size=48))
            got[i] = bytes(48) if skip and i not in s.C else got[i]
        strings = [got[i] for i in A]
        scores = {i: who[i].score(block=b, strings=strings) for i in set(A)}
        if None in scores.values():
            return None
        pads = {i: s.pad(b, i, sd)[1] for i, sd in zip(A, strings)}
        cells = {i: ((unpack(sent[i][1], 10) - pads[i]) % 1024).reshape(-1, N2) for i in A}
        picks = [steer(s, mu, sum(cells[i][k] for i in A) % 1024) for k in range(s.sizes[b])]
        return dict(b=b, A=A, ct=ct, scores=scores, cells=cells, picks=picks)

    def row(s, run, k): return [run["scores"][i][k] for i in run["A"]]
    def gap(s, run, k, row=None): return (sum(window(s.d, s.y)) // 2 - s.coins[run["b"], k] - sum(row or s.row(run, k))) % s.y.mod
    def lift(s, run, k, at): return [(o + s.gap(run, k)) % s.y.mod if r == run["A"].index(at) else o for r, o in enumerate(s.row(run, k))]

    def prove(s, run, k, lists):
        """lists: the scores that each active signer is shown. Adds proofs and summaries."""
        b, A = run["b"], run["A"]
        run.update(k=k, ctilde=run["picks"][k][2], proofs={i: s.who[i].prove(block=b, k=k, scores=lists[i]) for i in set(A)})
        if None in run["proofs"].values():
            return False
        run["own"], run["sums"], run["weights"] = {i: lists[i][A.index(i)] for i in A}, {}, {}
        for i in A:
            s.again(run, i)
        return True

    def again(s, run, i): run["sums"][i], run["weights"][i] = s.summed(run["b"], run["k"], run["ct"], run["ctilde"], i, run["own"][i], run["proofs"][i])

    def items(s, run, j, count=None, unread=()):
        read = s.who[j].reads(run["A"], count) - set(unread)
        return [None if i == j else run["proofs"][i] if i in read else run["sums"][i] for i in run["A"]]

    def answer(s, run, lists, bend={}, keys=None):
        """bend: other fields for some signers. keys: a way to the keys from vw, the weights and the sums. Adds what the sums give."""
        b, A, k = run["b"], run["A"], run["k"]
        asked = {j: dict(block=b, k=k, ctilde=run["ctilde"], scores=lists[j], items=s.items(run, j)) | bend.get(j, {}) for j in s.S}
        last = {j: s.who[j].answer(**asked[j]) for j in s.S}
        if None in last.values():
            return False
        run["vw"], run["gammas"] = s.seal(run["ct"], k, run["ctilde"], lists[s.good[0]], [run["sums" if "readers" in s.form else "proofs"][i] for i in A])
        run["parts"], run["sent"] = [sum(x[0][r] for x in last.values()) % P for r in range(s.f + 1)], {i: unpack(last[i][1], 23) for i in set(A)}
        return s.unlock(run, keys(run) if keys else run["parts"])

    def unlock(s, run, keys):
        locks = {i: s.lock(run["vw"], i, key) for i, key in reversed(list(zip(run["A"], keys)))}
        run["z"] = sum(run["sent"].values()) - sum(locks.values())
        offset, w1, ctilde, c = run["picks"][run["k"]]
        run["signature"] = st.combine(PS, s.A, s.t1, w1, ctilde, c, (offset + run["z"]) % Q)
        return True

    def check(s, run, i, j, w=None):
        """The point at j of a cheater's check value, from seeds that the cheaters hold."""
        return point(s.view, j, i, run["b"], run["ct"], run["k"], s.label(run["A"]), run["sums"][i], s.public(run["b"], run["k"], i, run["ctilde"], 0), w or run["weights"][i])

    def zeroed(s, run, i):
        """A summary under which the check value of cheater i is zero."""
        sm = run["sums"][i]
        return sm | dict(values=sm["values"][:3] + [(sm["values"][3] + s.check(run, i, 0)) % P])

    def blocks(s, sizes, pools=3, pool={}, **more):
        for _ in range(pools):
            if not s.pool(sizes, **pool):
                return
            yield from (run for b in range(len(sizes)) for run in [s.scored(b, **more)] if run and sizes[b])

    def lawful(s, run):
        """Calls the first attempt that passes. Gives True if all answer."""
        k = next((k for k, pick in enumerate(run["picks"]) if pick and s.passes(run["b"], k, s.row(run, k))), None)
        lists = dict.fromkeys(s.S, s.row(run, k or 0))
        return k is not None and s.prove(run, k, lists) and s.answer(run, lists)

    # The judges read all states.

    def opened_(s, run): return "z" in run and bool((run["z"] % Q == sum(s.who[i].bare for i in set(run["A"])) % Q).all())

    def outside(s, run, k):
        """True if no scores that the cheaters can prove on their leaves put the true total into the window (Lemma 9 (c))."""
        b, B, top, low = run["b"], s.bound / UNIT, 0, 0
        for j in set(run["A"]) & set(s.C):
            x, (shift, O) = s.who[j].seen, twist(s.tr, b, k, j)
            kc = np.append(x["kc"][k].astype(float), (s.bound**2 - x["kc"][k] @ x["kc"][k])**0.5)
            reach = -kc @ O @ x["hat"][k] / UNIT * (1 + 2**-10) * ENDS[max(l for l in range(16) if (int(x["u"][k]) + shift) % M <= BOUND[l])]
            top, low = top - B * B / 2 + margin(B) + max(reach, 0), low - B * B / 2 - margin(B) + min(reach, 0)
        v = (s.net.coin[s.pid, numbers(s.net, s.sizes)[b, k]] + sum(s.who[i].seen["n"][k] for i in set(run["A"]) - set(s.C))) * s.y.unit
        return v + top < s.d["level"] / 100 or v + low >= s.d["level"] / 100 + WINDOW

    def untested(s, run): return s.opened_(run) and s.outside(run, run["k"])

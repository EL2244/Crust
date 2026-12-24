"""A coordinator for nearer_inputs_toy.py that tells signers different names, and gives each signer a view on its own names."""
from types import SimpleNamespace

from _nearer_plays import *


class Views(Thief):
    """lists: the names told to each signer. played: for each signer, the names whose values the coordinator makes up in its view."""

    def pool(s, who, S, sizes, lists, played):
        s.who, s.S, s.sizes, s.lists, s.played = who, S, sizes, lists, lambda i, j: j in played.get(i, ())
        strings = [who[i].join(kid=s.kid, S=S, count=len(sizes), size=sizes[0], caller=([S], 64, 64), names=lists[i]) for i in S]
        pids = [who[i].start(strings=strings) for i in S]
        s.pid, s.good, s.real = pids[0], [i for i in S if not who[i].corrupt], [i for i in S if i in lists[i]]
        sent = {i: who[i].roots() for i in (S if len(set(pids)) == 1 else s.good)}
        if None in sent.values():
            return False
        s.coins = engine(s.net, s.pid)[0]
        s.path = {(j, b): [H("leaf", s.pid, b, k, j, bytes(32), obj([0] * 258)) for k in range(n)] for j in S for b, n in enumerate(sizes)}
        made_up = {j: ([obj([0] * 128)], [H("node", s.pid, b, j, s.path[j, b]) for b in range(len(sizes))]) for j in S}
        s.entries = {i: [(made_up[j] if s.played(i, j) else sent[j]) if j in lists[i] else ([], []) for j in S] for i in S}
        points = {i: who[i].toss(entries=s.entries[i]) for i in S}
        one = through([(S.index(i) + 1, points[i]) for i in s.good])      # one polynomial meets the points of all three honest signers
        s.tr = {i: who[i].ready(coefficients=one) for i in S}
        return None not in s.tr.values()

    def block(s, b, ctx=b"", msg=b"m"):
        """Gives for each honest response that was sent what is left on it, once the coordinator has taken off all that it can. None if no attempt is called."""
        S, who, L, played, cell, mu = s.S, s.who, s.lists, s.played, s.d["cell"], hashed(s.pk, ctx, msg)
        sent, sd = {i: who[i].commit(block=b) for i in s.real}, {j: s.net.rng.bytes(48) for j in S}
        known = lambda i, j: sd[j] if played(i, j) else who[j].state[b]["sd"] if who[j].corrupt else None
        digests = {i: [s.pad(b, j, sd[j])[0] if played(i, j) else sent[j][0] for j in L[i]] for i in s.real}
        total = {i: ml.pack(sum(s.pad(b, j, known(i, j))[1] if known(i, j) else unpack(sent[j][1], cell) for j in L[i]) % 2**cell, cell) for i in s.real}
        first = next(i for i in s.real if i in s.good)
        like = {i: i if i in s.real else next((j for j in s.real if L[j] == L[i]), first) for i in S}      # an idle signer is shown the content of an active one
        digest = {i: H("sum", s.pid, b, total[like[i]]) for i in S}
        got = {i: who[i].reveal(block=b, digests=digests[like[i]], total=total[i] if i in s.real else digest[i], approval=(s.kid, S, i, ctx, msg)) for i in S}
        ct = {i: H("content", s.tr[i], b, mu, digests[like[i]], digest[i]) for i in S}
        for i in s.real:
            for j in set(S) - set(L[i]):
                by = [x for x in (i, j) if who[x].corrupt]
                got[i] = xor(got[i], H("cover", ct[i], j, i, who[by[0]].gate(ct[i], j, i) if by else b"" if j in s.real else got[j].get(i, b""), size=48))
        strings = {i: [sd[j] if played(i, j) else got[j] for j in L[i]] for i in s.real}
        go = [i for i in s.real if [s.pad(b, j, x)[0] for j, x in zip(L[i], strings[i])] == digests[i]]
        if not set(go) & set(s.good):
            return {}
        score = {i: who[i].score(block=b, strings=strings[i]) for i in go}
        cells = {i: ((unpack(total[i], cell) - sum(s.pad(b, j, x)[1] for j, x in zip(L[i], strings[i]))) % 2**cell).reshape(-1, N2) for i in go}
        free = {i: [j for j in L[i] if played(i, j) or j not in go] for i in S}
        k = next((k for k in range(s.sizes[b]) if all(steer(s, mu, cells[i][k]) and (free[i] or s.passes(b, k, [score[j][k] for j in L[i]])) for i in go)), None)
        if k is None:
            return None
        fill = lambda i: (sum(window(s.d)) // 2 - s.coins[b, k] - sum(score[j][k] for j in L[i] if j not in free[i])) % 2**13
        scores = {i: [score[j][k] if j not in free[i] else fill(i) if j == free[i][0] else 0 for j in L[i]] for i in S}
        proof = {i: who[i].prove(block=b, k=k, scores=scores[i]) for i in go}
        blank = lambda j: dict(v=obj([0] * 311), sent=[0] * 18, x=0, salt=bytes(32), path=s.path[j, b])
        proofs = {i: [blank(j) if played(i, j) else proof[j] for j in L[i]] for i in S if all(played(i, j) or proof.get(j) for j in L[i])}
        ctilde = {i: steer(s, mu, cells[like[i] if like[i] in go else go[0]][k])[2] for i in S}
        last = {i: who[i].answer(block=b, k=k, ctilde=ctilde[i], scores=scores[i], proofs=proofs[i]) for i in s.good if i in proofs and (i in go or i not in s.real)}
        left = {}
        for i in (i for i in go if last.get(i)):
            vw, view = H("view", ct[i], k, ctilde[i], scores[i], proofs[i]), SimpleNamespace(tr=s.tr[i], bound=s.bound, pid=s.pid)
            key = sum(x[0][L[j].index(i)] for j, x in last.items() if x and i in L[j])
            for p in (p for p in who.values() if p.corrupt):      # cheaters form their parts of the key on the view of i
                points = [sp.point(p.view, p.me, j, (s.pid, b, ct[i], k), (s.pid, 0), x, s.entries[i][S.index(j)][0][0], Signer.public(view, b, k, j, ctilde[i], o)) for j, x, o in zip(L[i], proofs[i], scores[i])]
                key += int(sp.lock_share(p.view, p.me, i, vw, sum(w * y for w, y in zip(sp.field(vw, n=len(points)), points)) % P))
            left[i] = unpack(last[i][1], 23) - s.lock(vw, i, key % P) + sum(who[c].veil(vw, i) for c in L[i] if who[c].corrupt) - who[i].bare
        return left


SENT = []      # the honest signers that sent a response, for each play on other names whose pool ran


def split(S, corrupt, names, told={}, played={}):
    """True if an honest response opens, or a sum of such responses."""
    def play(net):
        key = made("teams", 5, 7, TRIO)
        who = loaded(net, key, S, corrupt)
        lead = Views(net, key[0], *key[2:], [who[c] for c in corrupt])
        if not lead.pool(who, S, (5,) * 8, {i: told.get(i, names) for i in S}, played):
            return False
        left = next((x for x in (lead.block(b) for b in range(8)) if x is not None), {})
        SENT.extend([sorted(left)] if told else [])
        return any(not (sum(left[i] for i in some) % Q).any() for r in range(len(left)) for some in combinations(left, r + 1))
    return play


# The signer that is told other names is idle on both lists, active on its own only, active on both, and active only on the list of the others.
SPLIT = (split((1, 4, 5, 6, 7), (1, 4), (1, 4, 6), {7: (1, 5, 6)}, {7: (5,)}), split((1, 4, 5, 6, 7), (5, 6), (1, 4, 6), {7: (1, 4, 7)}, {7: (1, 4)}),
         split((1, 2, 4, 5, 6), (1, 5), (1, 4, 6), {6: (2, 4, 6)}, {6: (2,)}), split((1, 2, 4, 5, 6), (1, 4), (2, 4, 6), {2: (1, 4, 6)}, {i: (1 if i == 2 else 2,) for i in (1, 2, 4, 5, 6)}))

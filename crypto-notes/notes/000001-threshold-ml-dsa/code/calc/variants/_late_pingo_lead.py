"""The coordinator of late_pingo_inputs.py. It holds no secret until a party falls, and a play may change what it sends."""
from _late_pingo import *

PAIR, OTHER, MADE = (b"context", b"m"), (b"context", b"other"), {}


def made(line, **change):
    """An honest key, made once under all rules. Gives description, strings, record and certificate."""
    at = (line, *sorted(change.items()))
    if at not in MADE:
        d, runs, rec, cert = born(World(65), line, **change)
        MADE[at] = d, [r.string for r in runs], rec, cert
    return MADE[at]


class Lead(Signer):
    def __init__(s, net, key, S=(), corrupt=(), second=(), told=None, again=False):
        """second: signers on another build. told: another description in each store."""
        super().__init__(net, "coordinator", True)
        s.read(told or key[0])
        s.kid, s.S, s.who, s.got, s.trs = s.record(*key[2:]), S, {i: Signer(net, i, i in corrupt) for i in S}, {}, {}
        for i, p in s.who.items():
            p.build, p.again = i in second, again
        s.up = all(p.load(description=told or key[0], string=key[1][i - 1], certificate=key[3]) for i, p in s.who.items())

    def approve(s, *pairs):
        """The act of the hosts, and no message."""
        for p in s.who.values():
            p.approved = {(s.kid, s.S, p.i, x) for x in pairs}

    def fall(s, i):
        s.who[i].corrupt = True
        assert sum(p.corrupt for p in s.who.values()) <= s.f
        return s.who[i]

    def begin(s, count, size, **more):
        """Steps 1 to 3."""
        turns = s.rule(s.S)
        s.sizes, s.turns, s.late = (size,) * count, tuple(turns[b % len(turns)] for b in range(count)), s.late and more.get("form") != PLAIN
        strings = [p.join(kid=s.kid, S=s.S, count=count, size=size, **more) for p in s.who.values()] if s.up else [None]
        pids = [p.start(strings=strings) for p in s.who.values()] if None not in strings else [None]
        s.entries = [p.roots() for p in s.who.values()] if None not in pids else [None]
        if None in s.entries:
            return False
        s.pid, (s.coins, s.dig) = pids[0], engine(s.net, pids[0])
        s.approve(PAIR, OTHER)
        return True

    def tossed(s, these, entries): return [(s.S.index(i) + 1, s.who[i].toss(entries=entries)) for i in these]
    def false(s, points): return through(points + [(9 + r, int(s.net.rng.integers(2**62))) for r in range(s.f + 1 - len(points))])
    def turned(s, entries, coefficients): return H("turn", H("list", s.pid, entries), s.dig, s.coins, coefficients)

    def shown(s, these, entries, coefficients):
        """Gives the tags that these signers send, by sender and receiver."""
        sent = {i: s.who[i].ready(coefficients=coefficients) for i in these}
        s.trs.update({i: s.turned(entries, coefficients) for i in these})
        return {(i, l): x for i in these for l, x in zip([l for l in s.S if l != i], sent[i] or ())}

    def echoed(s, i, tags): return s.who[i].at == "ready" or s.who[i].echo(tags=[tags.get((l, i)) or s.net.rng.bytes(32) for l in s.S if l != i])

    def pool(s, count, size, **more):
        if not s.begin(count, size, **more):
            return False
        tags = s.shown(s.S, s.entries, through(s.tossed(s.S, s.entries)[:s.f + 1]))
        s.tr = s.trs[s.S[0]]
        return all([s.echoed(i, tags) for i in s.S])

    def commits(s, b):
        s.got[b] = x = dict(sent={i: s.who[i].commit(block=b) for i in s.turns[b]})
        if None in x["sent"].values():
            return False
        x.update(digests=[c for c, _ in x["sent"].values()], total=ml.pack(sum(unpack(v, 10) for _, v in x["sent"].values()) % 1024, 10))
        return True

    def ask(s, b, i, pair, **more):
        x = s.got[b]
        return s.who[i].reveal(block=b, digests=x["digests"], total=x["total"] if i in s.turns[b] else H("sum", s.pid, b, x["total"]), pair=pair, **more)

    def ct(s, b, pair): return s.content(s.tr, b, pair, s.got[b]["digests"], H("sum", s.pid, b, s.got[b]["total"]))

    def strip(s, b, i, reply, ct, gate):
        """The reply of i less covers on these gates, if it opens cm. It tries the covers of this form and of the plain one."""
        A = s.turns[b]
        for senders in ([j for j in s.S if j != i], [j for j in s.S if j not in A], []):
            sd = reply
            for j in senders:
                sd = xor(sd, H("cover", ct, j, i, gate(j), size=48))
            if s.pad(b, i, sd)[0] == s.got[b]["digests"][A.index(i)]:
                return sd

    def scored(s, b, pairs=None):
        """Commit, Reveal and Score. pairs: another pair for some signers."""
        pair = lambda i: (pairs or {}).get(i, PAIR)
        if b not in s.got and not s.commits(b):
            return False
        x, A = s.got[b], s.turns[b]
        x.setdefault("replies", {}).update({i: s.ask(b, i, pair(i)) for i in s.S if i not in x.get("replies", {})})
        if None in x["replies"].values():
            return False
        more = x.get("gates", {})
        x["sd"] = {i: s.strip(b, i, x["replies"][i][1], s.ct(b, pair(i)), lambda j: more.get((j, i)) or x["replies"][j][0].get(i, b"")) for i in A}
        if None in x["sd"].values():
            return False
        scores = {i: s.who[i].score(block=b, strings=list(x["sd"].values())) for i in A}
        if None in scores.values():
            return False
        x["cells"] = {i: ((unpack(x["sent"][i][1], 10) - s.pad(b, i, x["sd"][i])[1]) % 1024).reshape(-1, N2) for i in A}
        x["pick"] = [steer(s, ml.message_hash(s.pk, *PAIR), c % 1024) for c in sum(x["cells"].values())]
        x["scores"] = [[scores[i][k] for i in A] for k in range(s.sizes[b])]
        return True

    def good(s, b): return [k for k, pick in enumerate(s.got[b]["pick"]) if pick and s.passes(b, k, s.got[b]["scores"][k])]

    def call(s, b, k):
        """Prove and Answer. Gives whether the locks opened, and the signature."""
        x, A = s.got[b], s.turns[b]
        (offset, w1, ctilde, c), scores = x["pick"][k], x["scores"][k]
        x["proofs"] = proofs = [s.who[i].prove(block=b, k=k, scores=scores) for i in A]
        last = {i: s.who[i].answer(block=b, k=k, ctilde=ctilde, scores=scores, proofs=proofs) for i in s.S} if None not in proofs else {0: None}
        if None in last.values():
            return False, None
        vw = H("view", s.ct(b, PAIR), k, ctilde, scores, proofs)
        z = (sum(unpack(last[i][1], 23) for i in A) - sum(s.lock(vw, i, sum(y[0][r] for y in last.values()) % P) for r, i in enumerate(s.keepers(A)))) % Q
        return bool((z == sum(s.who[i].bare for i in A) % Q).all()), st.combine(PS, s.A, s.t1, w1, ctilde, c, (offset + z - ml.times(c, s.phi[:N1] * INV % Q)) % Q)

    def sign(s, blocks=None):
        for b in blocks or range(len(s.sizes)):
            if not s.scored(b):
                return None
            for k in s.good(b)[:1]:
                sig = s.call(b, k)[1]
                if sig:
                    return sig

    def alone(s, j, b=0):
        """An active signer that is no keeper is led through steps 5 to 8 beside digests of the coordinator. Gives the attempt and the proof."""
        A, sent = s.turns[b], s.who[j].commit(block=b)
        if sent is None:
            return None
        sd = {i: s.net.rng.bytes(48) for i in A if i != j}
        digests = [sent[0] if i == j else s.pad(b, i, sd[i])[0] for i in A]
        total = ml.pack((unpack(sent[1], 10) + sum(s.pad(b, i, x)[1] + s.net.rng.integers(1024, size=N2 * s.sizes[b]) for i, x in sd.items())) % 1024, 10)
        reply = s.who[j].reveal(block=b, digests=digests, total=total, pair=OTHER)
        scores = reply and s.who[j].score(block=b, strings=[sd.get(i, reply[1]) for i in A])
        k = next((k for k, o in enumerate(scores or ()) if o), None)
        if k is None:
            return None
        first = next(i for i in A if i != j)
        listed = [scores[k] if i == j else (window(s.d)[0] + 500 - s.coins[b, k] - scores[k]) % 2**13 if i == first else 0 for i in A]
        proof = s.who[j].prove(block=b, k=k, scores=listed)
        return proof and (k, proof)

    def signs(s, x, tries=60):
        """True if a stock verifier takes a signature from the short vector x, made with wide nonces and no test."""
        pair = (b"", b"not approved")
        for _ in range(tries):
            y = np.rint(s.net.rng.standard_normal(N1 + N2) * np.repeat([105000, 20000], [N1, N2])).astype(np.int64)
            pick = st.steer(st.Key(PS, s.A, s.t0, 20000, flips=6), ml.message_hash(s.pk, *pair), image(s.A, y))
            sig = pick and st.combine(PS, s.A, s.t1, pick[1], pick[2], pick[3], (pick[0] + y[:N1] + ml.times(pick[3], x[:N1])) % Q)
            if sig:
                return ml.stock_verify(PS, s.pk, *pair, sig)
        return False

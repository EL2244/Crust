"""Moves on what a verifier is shown, and runs under all rules, for public_verdicts_inputs.py."""
from _verdicts_plays import *


def twin(p):
    """A copy of a party, taken now."""
    c = copy.copy(p)
    c.b, c.d, c.disk = copy.deepcopy(p.b), copy.deepcopy(p.d), copy.deepcopy(p.disk)
    return c


def changes(g, e):
    """29 changes of true evidence, each of one or two fields or attachments, or of none (same, and step at D3). Values keep their length and range, but for cut, roles, the request of R1 in views and the coins at D2."""
    st, r, j, kind = e["st"], g.r, e["st"]["j"], e["st"]["kind"]
    put, m, k, at = lambda **f: e | dict(st=st | f), e["msgs"], g.r.kept[j], needs(j, kind)[0]
    junk = g.w.block(r.table, H("junk"))
    last = st["answers"][-1]
    false = m[:2] + [m[2][:-2] + bytes([m[2][-2] ^ 16]) + m[2][-1:]] if kind == 0 else m[:2] + [bytes([m[2][0] ^ 64]) + m[2][1:]]
    blocks = [[cth(junk[at]) if (b, n) == (j // PER, at) else x for n, x in enumerate(d)] for b, d in enumerate(st["blocks"])]
    S = next(sorted(s) for p in g.P if p not in st["task"]["S"] for s in [set(st["task"]["S"]) - {max(others(st["task"]["S"], e["i"]))} | {p}])
    half = lambda ct: (tuple((x + Q // 3) % Q for x in ct[0]), ct[1])
    return dict(
        step=lambda: put(step=3), task=lambda: put(task=st["task"] | dict(S=S)), jr=lambda: put(jr=H("junk")), opener=lambda: put(opener=H("junk")), pick=lambda: put(pick=H("junk")), v=lambda: put(v=(st["v"] + 1) % P),
        cands=lambda: put(cands=(st["cands"][0] ^ 1 << 63, st["cands"][1])), flag=lambda: put(flag=1 - st["flag"]), coins=lambda: put(coins=[H("junk")] + st["coins"][1:]), late_coin=lambda: put(coins=st["coins"][:-1] + [H("junk")]),
        hashes=lambda: put(hashes=[H("sent", x) for x in false]) | dict(msgs=false), answers=lambda: put(answers=st["answers"][:1] + [flip(st["answers"][1][::-1], L * (2 * PER * 2 + 1) + 16 * 2 * WT * st["flag"])[::-1]] + st["answers"][2:]),
        cut=lambda: put(answers=st["answers"][:-2] + [st["answers"][-2] + last[:1], last[1:]]), fb=lambda: put(fb=H("junk")), views=lambda: put(views=[H("junk")] * 4, r1=(st["bid"], b"other", [j])), names=lambda: put(rec=H("junk")),
        digests=lambda: put(blocks=blocks) | dict(cts=e["cts"] | {at: junk[at]}), number=lambda: e | dict(i=others(st["task"]["S"], e["i"])[0]),
        message=lambda: e | dict(msgs=false), roles=lambda: e | dict(msgs=m[::-1]), place=lambda: e | dict(cts={n: r.blocks[(j // PER + 1) % 2][n] for n in e["cts"]}), ciphertext=lambda: e | dict(cts=e["cts"] | {at: junk[at]}),
        ctz=lambda: e | dict(ctz=half(ct_z(r.table, challenge(st["pick"])))), ctb=lambda: e | dict(ctb=const(0)), sw=lambda: e | dict(sw=[half(k["sw"][0])] + k["sw"][1:]), ctv=lambda: e | dict(ctv=half(k["ctv"])),
        group=lambda: e | dict(group=r.group | dict(seed=H("junk"))), t0=lambda: e | dict(t0=[t ^ 1 for t in r.t0]), same=lambda: e)


def altered(sh, how, kind, n, w):
    g = setup(w, sh)
    g.r.dispute(attempt(g, g.one), kind, upto=n)
    return framed(g, g.v.judge(e=changes(g, g.r.said[1, n])[how]()))


def false_table(sh, w):
    g = setup(w, sh)
    t = g.card["table"]
    g.v.load(table=t | dict(zero=[(tuple(x + 1 for x in t["zero"][0][0]), t["zero"][0][1])] + t["zero"][1:]))
    g.r.dispute(attempt(g, g.one), 0, 1)
    return framed(g, g.v.judge(e=g.r.said[1, 6]))


def leaning(sh, w):
    """The cheaters read the offsets of party 1 at D2 and sign the same. The coordinator tells them the coin of D3, so they pass D6."""
    g = setup(w, sh)
    r = g.r
    def change(name, i, m):
        if name == "d2" and i in g.C:
            g.P[i].lie["offsets"] = [min(x, 510) for x in whole(r.last[1]["a"][2 * NY + NW:2 * NY + 3 * NW], NW, 512)]
            g.P[i].lie["cn"] = r.coins[coin_place(j, 0, 1)]
        return m
    j, r.change = attempt(g, g.one), change
    r.dispute(j, 0)
    return framed(g, g.v.judge(e=r.said[1, 6], rest=[r.said[i, 6] for i in g.C]))


def copies(g, j):
    """Two runs of one dispute on copies that were taken after R3, with other flags and candidates."""
    r, saved, out = g.r, {i: twin(p) for i, p in g.P.items()}, []
    for flag in (1, 0):
        r.dispute(j, 1, flag, cands=flag)
        out.append(r.said)
        g.P.update(saved)
    return out


def joined(sh, w):
    g = setup(w, sh)
    a, b = copies(g, attempt(g, g.one))
    return framed(g, g.v.judge(e=b[1, 3], earlier=a[1, 2]))


def paired(sh, how, w):
    """Two statements of the honest parties 1 and 2."""
    g = setup(w, sh)
    r = g.r
    r.alike = how == "dn"
    attempt(g, g.two)
    r.change = lambda name, i, m: m | (dict(cn=H("junk")) if (name, i, how) == ("d3", 2, "coin") else {})
    r.dispute(0, 1, upto=3)
    a, b = r.said[1, 3], r.said.get((2, 3))
    if how == "coin" and b:
        b = b | dict(st=b["st"] | dict(coins=[H("junk")]))
    if how == "dn":
        r.dispute(1, 1, upto=3)
        b = r.said[2, 3]
    if how == "unsigned":
        b = b | dict(st=b["st"] | dict(answers=b["st"]["answers"][:2] + [flip(b["st"]["answers"][2], 2 * 16 * VEC)]))
    b = dict(early=r.said[2, 2], self=a).get(how, b)
    return bool(b) and both(g, g.v.pair(a=a, b=b))


def clean(g):
    """No statement of an honest party and no two of them are evidence."""
    mine = [e for (i, _), e in g.r.said.items() if i in g.H]
    return bool(mine) and all(g.v.judge(e=e) is False for e in mine) and not any(g.v.pair(a=a, b=b) for a in mine for b in mine)


def plain_run(sh, w):
    """All are honest. Each attempt of two sessions is disputed, on both kinds and flags."""
    g = setup(w, sh | dict(C=()), honest=True)
    g.v.take(rec=g.r.record["rec"], reports=[p.report() for p in g.P.values()], **body(g.r.record))
    g.r.batch(list(g.P)[-g.T:], 2)
    sorts = g.r.session([0, 2]) | g.r.session([1, 3], b"other")
    return "missed" not in sorts.values() and all(g.r.dispute(j, int(x != "signed" or j == 3)) and clean(g) for j, x in sorts.items())


def careless(sh, lie, w):
    """A cheater that signs its false answers is convicted, alone or in a pair, and no honest party is."""
    g = setup(w, sh, honest=True)
    c = g.C[0]
    g.P[c].lie = dict(lie)
    g.r.dispute(attempt(g, g.one, "missed"))
    out = [g.v.judge(e=x[0]) if len(x) == 1 else g.v.pair(a=x[0], b=x[1]) for x in g.r.shown]
    return bool(out) and all(x and g.hosts[c]["name"] in x for x in out) and not named(g) and clean(g)


def no_evidence(sh, how, w):
    """A cheater gets a verdict that nobody else can check: by silence, by no signature, or at the gate of R1."""
    g = setup(w, sh, honest=True)
    g.P[g.C[0]].lie = dict(silent=dict(z=2**20, silent=3), unsigned=dict(z=2**20, unsigned=3), gate=dict(gate=1))[how]
    if how == "gate":
        g.r.batch(g.one), g.r.session([0])
    else:
        g.r.dispute(attempt(g, g.one, "missed"))
    held = list(getattr(g.r, "said", {}).values())      # all statements that the coordinator holds
    hit = g.r.struck | g.r.named | set().union(*g.r.marked)
    return g.C[0] in hit and not named(g) and not g.r.struck & set(g.H) and not any(g.v.judge(e=e) for e in held) and not any(g.v.pair(a=a, b=b) for a in held for b in held)


def worlds(sh, seed, w):
    """Proposition 1: party 1 sends a false R3 message and signs its true statement, or the coordinator changes the message."""
    seen = []
    for world in "AB":
        g = setup(World(seed), sh, honest=world == "A")
        g.P[1].lie = dict(z=2**20, disown=True) if world == "A" else {}
        g.r.batch(g.one), g.r.session([0])
        m = g.r.kept[0]["msgs"][1]
        if world == "B":
            m[2] = m[2][:-4 * NY] + pack([x + (2**20 if n == 0 else 0) for n, x in enumerate(whole(m[2][-4 * NY:], NY, 256 * q))], 256 * q)
        g.r.dispute(0, 1, upto=2)
        seen.append((g.r.said[1, 2], g.v.judge(e=g.r.said[1, 2])))
    return plain(seen[0]) == plain(seen[1]) and seen[0][1] is None


def resumed(sh, w):
    g = setup(w, sh)
    a, b = copies(g, attempt(g, g.two))
    g.r.said = {(i, (n, 0)): e for (i, n), e in a.items()} | {(i, (n, 1)): e for (i, n), e in b.items()}
    return len(g.r.said) == 6 * g.T and clean(g)


def copied_key(sh, w):
    """A cheater lists the public key of party 1 as its own."""
    g = setup(w, sh, register=False)
    g.r.change = lambda name, i, m: g.P[i].lie.update(key=g.r.last[1][1]) or m if name == "k1" and i in g.C else m
    g.r.register(), told(g, g.v, g.r.record)
    g.r.dispute(attempt(g, g.one), 0)
    return g.r.entries[0][1] == g.r.entries[g.C[0] - 1][1] and clean(g) and not any(framed(g, g.v.judge(e=e | dict(i=i))) for e in g.r.said.values() for i in g.P)


def by_group(sh, w):
    """The record comes under a signature of the group, and a second coordinator takes it from reports."""
    g = setup(w, sh, honest=True)
    x, g.v.record = g.r.record, None
    g.P[1].approve(ctx=g.card["records"], msg=H("junk")), g.P[1].approve(ctx=g.card["records"], msg=x["rec"])
    g.r = Lead(w, g.card, g.P, via="two")
    return (not w.group_sign(g.r.group, g.card["records"], H("junk")) and g.v.take_signed(rec=x["rec"], sig=w.group_sign(g.r.group, g.card["records"], x["rec"]), **body(x)) and told(g, g.r, x)
            and g.r.dispute(attempt(g, g.two), 0) and clean(g))


def malformed(sh, kind, w):
    """A showing that lacks a part or has a further field is discarded, and so is a cheater's signed statement with a field out of range."""
    g = setup(w, sh)
    g.r.dispute(attempt(g, g.one), kind)
    e, c = g.r.said[1, 6], g.r.said[g.C[0], 6]
    less = lambda d, k: {a: b for a, b in d.items() if a != k}
    shown = [less(e, k) for k in e] + [e | dict(st=less(e["st"], k)) for k in e["st"]] + [e | dict(st=e["st"] | dict(more=b"")), e | dict(msgs=e["msgs"][:2]), e | dict(cts={})]
    st, task = c["st"], c["st"]["task"]
    for f in (dict(task=task | dict(blocks=9), blocks=st["blocks"][:1] * 9), dict(task=task | dict(S=task["S"][::-1])), dict(task=task | dict(S=list(g.P))), dict(blocks=[b[:1] for b in st["blocks"]]), dict(j=4), dict(kind=2), dict(flag=2),
              dict(v=P), dict(cands=(0, [(0, 0)] * 5)), dict(views=st["views"][:3] + [st["views"][3]] * 2), dict(hashes=st["hashes"][:2])):
        x = st | f
        x["bid"] = bid_of(x["sid"], x["blocks"])
        dn = w.dn(w.view(g.r.kid, x["rec"], x, x["j"]), task["root"], x["kind"])
        shown.append(c | dict(st=x, dn=dn, sig=w.sign(g.P[c["i"]].disk["sk"], w.stated(dn, c["i"], x, g.card["layout"]))))
    return all(g.v.judge(e=x) is None for x in shown)


def walk(sh, kind, w):
    """Each two changes in turn, on each statement of party 1. They change up to four places."""
    g, tried = setup(w, sh), 0
    g.r.dispute(attempt(g, g.two), kind)
    for n in (2, 3, 6):
        for a, f in changes(g, g.r.said[1, n]).items():
            for b, h in changes(g, f()).items():
                e = h()
                tried += 1
                if framed(g, g.v.judge(e=e, earlier=g.r.said[1, 2], rest=[g.r.said[p, n] for p in others(g.two, 1)])) or both(g, g.v.pair(a=e, b=g.r.said[2, n])):
                    return False
    WALKED.append(tried)
    return True


WALKED = []

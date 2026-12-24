"""The flag in the view and the replay of a held session (proofs/stateless-four-signing.md), on the toy of four_release_inputs.py.

Run:  python3 four_flag_cache.py   (under a minute)

Parties get the cache of Algorithm 8 of the specification: Next is taken if the held session leads to the view that it names, and else the coordinator sends Replay.
The coordinator starts with no held session, and the cheater is silent in its own triples. Its move comes once an honest E1 has taken the slots of step 7: it sends E1 the same session with the other flag.
The last part replays a held session in two requests, one to each evaluator.
"""
import sys

from _four_release_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def view(t, st, ds):
    c = t.key()
    V = H("V0", c.kd, c.ver, c.mu(st["M"]), st["kind"], st["roles"], st["items"])
    for d in ds:
        V = H("V", V, d["slots"])
        V = H("flag", V, d["flag"]) if "flag" in d and t.n.has("view flag") else V
    return V


def flagged(d, flag, approval): return dict(inbox=d["inbox"], slots=d["slots"], flag=flag, **(dict(approval=approval) if flag == "open" else {}))


def replay(t, j, st, ds):
    out = t.p[j].ask(st, ds)
    t.cache[j] = None if "stop" in out else (wire(st), wire(ds))
    return out


def step_on(t, j, st, ds):
    "Next, and Replay after Cache."
    h = t.cache.get(j)
    if h and view(t, h[0], h[1] + ds[-1:]) == view(t, st, ds):
        return replay(t, j, h[0], h[1] + ds[-1:])
    t.replays += 1
    return replay(t, j, st, ds)


def run(t, M, kind, roles, items, facts, flag=None, approval=None):
    st, got, live = {j: dict(M=M, kind=kind, roles=roles, items=items, facts=facts.get(j, {})) for j in roles}, {j: [] for j in roles}, list(roles)
    t.pubs = pubs = {j: {} for j in roles}
    for rd in range(5):
        outs = {j: dict(stop="silent") if j == t.J and t.silent else step_on(t, j, st[j], got[j]) if rd else replay(t, j, st[j], []) for j in live}
        if rd == 3 and t.move and roles[1] != t.J:
            replay(t, roles[1], st[roles[1]], got[roles[1]][:2] + [flagged(got[roles[1]][2], *t.move)])
        for j, o in outs.items():
            for k, v in (o.get("pub") or {}).items():
                pubs[j][k] = pubs[j].get(k, []) + v if k == "facts" else v
            pubs[j]["last"] = (o.get("pub") or {}).get("facts", [])
        if any("stop" in o for o in outs.values()):
            return None
        slots = {(j, to): H(m) for j, o in outs.items() for to, m in o["out"].items()}
        live = [j for j in live if not pubs[j].get("done")]
        for j in live:
            d = dict(inbox={f: o["out"][j] for f, o in outs.items() if j in o["out"]}, slots=slots)
            got[j].append(flagged(d, flag, approval or {}) if rd == 2 and flag else d)
        if not live:
            t.kept = (roles, st, got)
            return pubs


def group(seed, drop, source, J, silent):
    t, M = Group(Place(seed, drop), source, J), round_of(3)
    t.cache, t.silent, t.move, t.replays = {}, silent, None, 0
    t.allow(M)
    t.tick(3)
    return t, M, {} if source == "clock" else t.cert(3) if source == "cert" else dict(sigs=t.votes(M, t.good))


def ends(drop, flag, move):
    "Rounds that end in six passes through the order, and the replays that they cost."
    done = replays = 0
    for source in ("clock", "cert", "votes"):
        for seed in range(4):
            for J in FOUR:
                t, M, a = group(10 * seed + J, drop, source, J, True)
                t.move = move and (("hold", None) if flag == "open" else ("open", a))
                done += true(t, M, Lead(t).drive(M, "open", a, sweeps=6)) if flag == "open" else Lead(t).drive(M, "hold", sweeps=6) == t.clear(M)[1]
                replays += t.replays
    return done, replays


def two_requests(source, as_, seed):
    t, M, a = group(seed, (), source, 3, False)
    Lead(t).drive(M, "hold", order=[roles_for(3, as_)])
    (_, E1, E2), st, got = t.kept
    m = t.p[E2].ask(st[E2], got[E2][:2] + [flagged(got[E2][2], "open", a)])["out"][E1]
    return true(t, M, t.p[E1].ask(st[E1], got[E1][:2] + [flagged(got[E1][2], "open", a), dict(inbox={E2: m}, slots={(E2, E1): H(m)})])["pub"]["sig"])


Group.run = run
for drop in ((), ("view flag",)):
    print("the view does not read the flag" if drop else "the view reads the flag")
    for flag in ("open", "hold"):
        for move in (False, True):
            done, replays = ends(drop, flag, move)
            check("coordinator under %s, %s: %d of 48 end, %d replays" % (flag, "the other flag at E1" if move else "no move", done, replays), done == (0 if drop and move else 48))
got = sum(two_requests(source, as_, seed) for source in ("clock", "cert", "votes") for as_ in ("D", "out") for seed in range(4))
check("a held session with honest evaluators signs in two requests: %d of 24" % got, got == 24)
sys.exit(1 if bad else 0)

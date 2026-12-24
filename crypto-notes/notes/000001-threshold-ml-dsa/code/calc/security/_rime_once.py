"""Parts of the plays on the one-round forms of Rime (specs/rime-variants.md section 8).
Signers run the reference unchanged, and so does the coordinator unless a play says what it changes."""
import copy

from _rime_play import *

STAMPED, PLAIN = 10, 13
FORM = {STAMPED: "stamped", PLAIN: "plain"}


def signers(key, S): return {i: (stamped.StampedSigner if key.P.form == "stamped" else plain.PlainSigner)(key.shares[i]) for i in S}


def ahead(xs, name, old=None, keep=(), bind=True):
    """The rounds before the message. The parties in keep make no new Commit, and the coordinator lists their values of the batch old again."""
    g = next(iter(xs.values())).g
    handles = {i: old.m[i].hd if i in keep else x.offer(fresh(f"{name}/offer/{i}", 48)) for i, x in xs.items()}
    co = (stamped.StampedSession if g.P.form == "stamped" else plain.PlainSession)(g, handles)
    asks = co.commit_requests({i: fresh(f"{name}/salt/{i}") for i in xs})
    co.made = {i: old.made[i] if i in keep else xs[i].commit(b, fresh(f"{name}/next/{i}", 48)) for i, b in asks.items()}
    co.take_commitments(co.made)
    if g.P.form == "stamped" and bind:
        co.take_bindings({i: xs[i].bind(b) for i, b in co.bind_requests().items()})
    return co


def requests(co, message, name, ctx=b""):
    """The Sign requests. The coordinator keeps the content, with its digits, and the label of the masks, which follow from public values."""
    g, P = co.g, co.P
    if P.form == "stamped":
        asks = co.sign_requests(ctx, message)
        co.content = stamped.content(g, co.stamp[:64], core.num(co.stamp[64:]), ctx, message)
    else:
        asks = co.sign_requests(ctx, message, fresh(f"{name}/bind"))
        at = 64 + 64 * P.T + len(co.total)
        co.content = plain.batch(g, co.S, [m.cm for m in co.m.values()], co.total, ctx, message)
        plain.passes(P, co.content, next(iter(asks.values()))[at:at + 32])
    co.lb = core.H(P, b"challenges", [co.content.ssid, b"".join(p.ctilde if p else bytes(P.dsa.ctilde) for p in co.picks)])
    return asks

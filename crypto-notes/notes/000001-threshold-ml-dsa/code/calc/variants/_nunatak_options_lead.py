"""The network of nunatak_options_inputs.py: scenes, honest relays and judges."""
from _nunatak_options_sign import *

ROLES = (0, 1, 2)


def scene(net, form, bad=None, forms={}):
    """Three parties keep a share and take the key. A corrupt party reports to each reader the form that this reader reports."""
    ps = [Signer(net, i, i == bad) for i in range(3)]
    if not all([p.keep(form=tuple(forms.get(p.i, form))) for p in ps]):
        return None
    said = [p.report() for p in ps]
    return ps if all([p.take_key(forms=[said[p.i if q.corrupt else q.i] for q in ps]) for p in ps]) else None


def ask(ps, new, att=None, old=(), roles=ROLES):
    D, E1, E2 = (ps[i] for i in roles)
    rq = E1.propose(roles=roles, new=new, old=list(old), att=list(range(new)) if att is None else att)
    a = rq and E2.answer(**rq)
    return a and E1.request(**a)


def exchange(E1, E2, sid, edit=lambda e, j, y: y, lead=1):
    """Relays bodies. At once, the signer lead sends before the other, who may read this body first."""
    E = {1: E1, 2: E2}
    for j in range(99):
        if E1.form.exchange == "once":
            y = {lead: E[lead].send(sid=sid)}
            E[3 - lead].lie["early"] = y[lead]
            y[3 - lead] = E[3 - lead].send(sid=sid)
            if not all(y.values()) or not all([E[3 - e].take(sid=sid, body=edit(e, j, y[e])) for e in (1, 2)]):
                return
        else:
            for e in (1, 2):
                y = E[e].send(sid=sid)
                if not y or not E[3 - e].take(sid=sid, body=edit(e, j, y)):
                    return


def batch(ps, new, att=None, old=(), roles=ROLES, parts=lambda x: x, **how):
    D, E1, E2 = (ps[i] for i in roles)
    m = ask(ps, new, att, old, roles)
    x = m and D.deal(**m)
    if not x:
        return None
    sid, x = name(m["rq"]), parts(x)
    if E1.begin(sid=sid, part=x[0]) and E2.begin(sid=sid, part=x[1]) and not D.net.ideal:
        exchange(E1, E2, sid, **how)
    return sid


def give(p, word, M, w=1, roles=ROLES):
    p.disk["consents"].add(word)
    return p.consent(word=word, M=M, roles=roles, w=w)


def relay(E1, E2, frame, word, log=None):
    """Relays a session to its end, and gives the signatures that came out."""
    sigs = []
    while frame and frame["items"]:
        log is None or log.append(frame)
        back = E2.second(first=frame["first"], session=frame["session"], items=frame["items"], word=word)
        if not back:
            break
        sigs += back["signatures"]
        log is None or log.append(back)
        frame = back["items"] and E1.first(**back)
        sigs += frame.get("signatures", []) if frame else []
    return sigs


def sign(ps, M, w=1, roles=ROLES, log=None):
    give(ps[roles[2]], M, M, roles=roles)
    return relay(ps[roles[1]], ps[roles[2]], give(ps[roles[1]], M, M, w, roles), M, log)


def false(net):
    """An honest signer kept a rounding that is not the true one."""
    for rq, f, g, hat in net.seen["kept"]:
        G_, H_, _ = net.truth(f, rq, {at: g[at] for at in rq["old"]})
        if any((g[at] != G_[at]).any() for at in g) or any((a != b).any() for a, b in zip(hat, H_)):
            return True
    return False


def true_view(y):
    """The true commitment of an attempt, and whether its true values pass under the challenge that the honest signer used."""
    net, rq = y.s.net, y.s.batch[y.a[0]]["rq"]
    p = [net.piece(y.s.form, net.pair[i], *y.a, y.at, g) for i, g in zip(rq["roles"][::-1], (None, None, y.g))]
    w1 = (y.held["hat"] - p[0]["eta"] - p[1]["eta"]) % 16
    psi, low = (sum(x["xi"] for x in p) + 8 * times(y.c, KEY.s[:1280])) % Q, (sum(x["low"] for x in p) - 16 * times(y.c, KEY.s[1280:])) % Q
    return w1, test(psi, low, w1, y.ct0)


def rejected(net): return any(not y.s.corrupt and not true_view(y)[1] for y in net.seen["released"])
def moved(net): return any(not y.s.corrupt and (true_view(y)[0] != y.w1).any() for y in net.seen["released"])


def divide(v, c):
    """v / c in R_q, or None."""
    ch = ntt(c)
    return None if (ch == 0).any() else intt(ntt(v.reshape(-1, 256)) * np.array([pow(int(x), -1, Q) for x in ch]) % Q).reshape(-1)


def is_key(s1): return s1 is not None and bool(((s1 - KEY.s[:1280]) % Q == 0).all())

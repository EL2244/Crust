"""The coordinator of resets_links_inputs.py. It sees each message, and sends only what its view fixes."""
from _resets_links_steps import *


class Stall(Exception):
    """A party has refused."""


def ask(n, p, what, **msg):
    out = getattr(p, what)(**n.guard(msg))
    if out is None:
        raise Stall(what)
    return n.show(out)


def profile(kind="cores", f=1, M=None, T=None, **more):
    M = M or 2 * f + 1
    return dict(dict(kind=kind, f=f, M=M, T=T or (f + 1 if kind == "cores" else 2 * f + 1), links=True, panel=False, summed=False, noted=False, approval=False, clocked=False), **more)


def start(n, stores, pro, who=None): return {j: Proc(n, stores[j], pro) for j in (stores if who is None else who)}
def draws(n, ps, secret=()): return {j: n.draw(j in secret) for j in ps}
def copies(n, ps, who): return {j: n.copy(ps[j]) for j in who}


def link_open(n, ps, bytes_, members=None, **more):
    """The first two steps of a run of links."""
    members = members or sorted(ps)
    salts = {j: ask(n, p, "link_salt", setup=p.store["name"], members=members, draw=bytes_[j]) for j, p in ps.items()}
    sent = {j: ask(n, p, "link_send", salts=salts, **more) for j, p in ps.items()}
    return dict(salts=salts, sent=sent, members=members, draws=bytes_, lid=next(iter(ps.values())).mem["pend"]["lid"])


def link_close(n, ps, rec, change=None):
    for j, p in ps.items():
        ask(n, p, "link_form", parts={**{l: rec["sent"][l][j] for l in rec["members"] if l != j}, **(change or {}).get(j, {})})
    return rec


def links(n, ps, secret=(), **more): return link_close(n, ps, link_open(n, ps, draws(n, ps, secret), **more))


def relink(n, ps, rec, parts=None):
    """Restarted processes go through a recorded run on the old bytes. parts replaces what they take from absent members."""
    for j, p in ps.items():
        ask(n, p, "link_salt", setup=p.store["name"], members=rec["members"], draw=rec["draws"][j])
        ask(n, p, "link_send", salts=rec["salts"])
    return link_close(n, ps, rec, parts)


def forge(n, p, l, lid, k=None):
    """A ciphertext of the adversary to p, under a MAC from l that it forms from what it knows."""
    ct, _ = n.encaps(p.store["ek"][p.name], n.show(n.rng.bytes(32)))
    return n.show((ct, p.link_mac(n.peek(k or p.lasting(l)), lid, l, p.name, ct)))


def pose(n, store, pro, lid, ps, members):
    """The adversary plays a fallen party under lid, on the keys that its view gives."""
    assert store["j"] in n.fallen
    a = Proc(n, store, pro)
    keys = {j: n.peek(p.mem["links"][lid]["keys"][a.name]) for j, p in ps.items() if a.name in p.mem["links"].get(lid, {}).get("keys", {})}
    a.mem["links"][lid] = dict(setup=store["name"], members=members, keys=keys, sent={}, got={}, secret=False)
    return a


def request(n, ps, kid, lid, prep, guards, prog, carried=None, bytes_=None, asked=None):
    bytes_ = bytes_ or draws(n, ps)
    salts = {j: ask(n, p, "salt", kid=kid, lid=(asked or {}).get(j, lid), draw=bytes_[j]) for j, p in ps.items()}
    return dict(kid=kid, lid=lid, prep=prep, guards=guards, prog=prog, carried=carried, salts=salts)


def adopt(a, req): a.mem["salt"] = dict(salt=req["salts"][a.name], kid=req["kid"], lid=req["lid"], mark=a.whole(req["kid"]))
def join(n, ps, req): return {j: ask(n, p, "join", **req)["macs"] for j, p in ps.items()}
def joined(n, ps, macs): return {v: ask(n, p, "joined", total=sum32(macs[l][v] for l in macs if l != v)) for v, p in ps.items()}


def add(n, pro, guards, senders, seal, sent, g, r):
    """The sum of a place, with the seals taken off."""
    key = lambda j: seal_key(n, pro["summed"], guards, j, [sent[l]["tags"][j] for l in guards if l != j], r, g)
    return sum(sent[j]["term"] - (n.one(key(j)) if seal else 0) for j in senders)


def answer(n, ps, sent, value=None):
    """The reply to a round of a batch: the sum, or a value that the coordinator makes up."""
    p = next(iter(ps.values()))
    b = p.mem["batch"]
    _, senders, seal = plan(p.pro, b["prog"], b["prep"], b["guards"])[b["r"] - 1]
    if value is None:
        value = add(n, p.pro, b["guards"], senders, seal, sent, b["g"], b["r"])
    notes = {j: m["note"] for j, m in sent.items() if m.get("note")}
    return {v: ask(n, q, "reply", value=value, notes=notes) for v, q in ps.items()}


def finish(n, ps, terms, step="verdict"): return {v: ask(n, p, step, total=sum(terms[l][v] for l in terms if l != v)) for v, p in ps.items()}
def rounds(n, ps, macs): return next(iter(finish(n, ps, answer(n, ps, answer(n, ps, joined(n, ps, macs)))).values()))
def batch(n, ps, *a, **more): return rounds(n, ps, join(n, ps, request(n, ps, *a, **more)))


def keyed(n, ps, req):
    """The key of this key generation is the one that the judge watches."""
    p = next(iter(ps.values()))
    n.key = n.value(p.store["name"], "s", p.mem["batch"]["rid"])


def keygen(n, ps, lid):
    p = next(iter(ps.values()))
    req = request(n, ps, H("profile", p.pro), lid, sorted(ps), sorted(ps), "key")
    macs = join(n, ps, req)
    keyed(n, ps, req)
    return H("keyname", rounds(n, ps, macs))


def sign(n, ps, kid, g, message="m", top=None, **more):
    """The steps on cores. It gives Top and the sum of the last step."""
    for p in ps.values():
        p.approve(kid, message)
    sent = [ask(n, p, "top", attempt=(g, "attempt"), message=message, **more) for p in ps.values()]
    top = n.guard(sum(sent)) if top is None else top
    return top, sum(ask(n, p, "nonce", attempt=(g, "attempt"), top=top) for p in ps.values())


def begin(n, ps, kid, online, signers, items, mu="m", again=False, approve=True, **more):
    for j in signers:
        if approve and j in ps:
            ps[j].approve(kid, mu)
    return {j: ask(n, p, "start", kid=kid, online=online, signers=signers, again=again, mu=mu, items=items, **more) for j, p in ps.items()}


def votes(n, ps, sent): return {v: ask(n, p, "approvals", total=sum32(m["macs"][v] for l, m in sent.items() if v in m["macs"])) for v, p in ps.items()}


def top_of(n, ps, sent):
    p = next(iter(ps.values()))
    r = p.mem["run"]
    senders, seal = r["S"] if p.pro["panel"] else r["O"], p.pro["panel"] and "top gated" not in n.drop
    return [add(n, p.pro, r["guards"], senders, seal, {j: m[i] for j, m in sent.items()}, r["g"], (1, i)) for i in range(len(r["ats"]))]


def shift(n, ps, tops): return [sum(x) for x in zip(*[ask(n, p, "run_reply", value=tops) for p in ps.values()])]


def run(n, ps, kid, online, signers, items, mu="m", release=True, **more):
    """A whole run, or one that stops after Low. It gives Top of the first attempt and the two openings after the pass."""
    sent = begin(n, ps, kid, online, signers, items, mu, **more)
    if "macs" in next(iter(sent.values())):
        sent = votes(n, ps, sent)
    tops = top_of(n, ps, sent)
    value = shift(n, ps, tops)
    low = finish(n, ps, {v: ask(n, p, "run_reply", value=value) for v, p in ps.items()}, "run_low")
    z = {v: ask(n, p, "run_release") for v, p in ps.items() if release}
    return tops[0], [sum(sum(x.values(), [])) for x in (low, z)]


def period(*ps):
    for p in ps:
        for _ in range(PERIOD):
            p.tick()


def leave(n):
    """The period of the good party runs out, and it falls."""
    g, n.late = getattr(n, "late", None), None
    if g:
        period(g)
        n.fall(g.name)


def play(f):
    """A play yields its judge first. A refusal ends its moves, a fall that is still due takes place, and the judge reads what has shown."""
    @functools.wraps(f)
    def run_(n, *a, **more):
        moves = f(n, *a, **more)
        judge = next(moves)
        try:
            next(moves, None)
        except Stall:
            pass
        leave(n)
        return judge()
    return run_

"""Disks, processes and an ideal session for gyre_operators_inputs.py. The process stands for the library: it makes the tests J4, J5, S7, S8 and one echo for a name, and asks its operator for each approval. Operators and clients make W5."""
from _inputs_kit import *


def dig(com): return H("committee", com)
def counts(com): f, T, keys = com; a = min(f, len(keys) - T); return f, T, len(keys), a
def hsh(out): return H("output", out)
def sid_of(ns, op): return H("sid", ns, op)
def task(kind, out=None, target=None, tag=0): return (kind, out, target, tag)
def commit(blank, share, r): return H("com", blank, repr(share), r)  # a share of a blank output has another shape than one under a key (A4)
def at(points, x=0):
    """The value at x of the polynomial through the points."""
    s = Lin()
    for j, v in points.items():
        w = 1
        for k in points:
            if k != j: w = w * (x - k) * pow(j - k, -1, PRIME) % PRIME
        s = s + v * w
    return s


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop); n.pks, n.released, n.opened, n.stuck, n.heard, n.tap, n.state = {}, set(), [], False, {}, None, set()
    def fresh_form(n): return n.stream(n.rng.bytes(32), 1)[0]
    def pk(n, v): k = H("pk", repr(v)); n.pks[k] = v; return k
    def sig(n, v, msg): return H("signature", repr(v), msg)
    def verify(n, key, msg, s): return key in n.pks and s == n.sig(n.pks[key], msg)
    def seal(n, seed, names, pos, share, r):
        nonce = n.F(seed, "nonce", names[1], pos, repr(share), r)
        return nonce, share + n.stream(seed, 1, "pad", names, pos, nonce)[0], xor(r, n.F(seed, "mask", names, pos, nonce))
    def unseal(n, seed, names, pos, nonce, body, rm):
        share, r = body - n.stream(seed, 1, "pad", names, pos, nonce)[0], xor(rm, n.F(seed, "mask", names, pos, nonce))
        return (share, r) if nonce == n.F(seed, "nonce", names[1], pos, repr(share), r) else None
    def endorsed(n, ns, out, cert, signer):
        """S7 but for the approval."""
        f, keys, h = signer[0], signer[2], hsh(out)
        good = {p for p, s in cert if 0 < p <= len(keys) and n.valid(keys[p - 1], s, "endorse", ns, out["sid"], p, h)}
        own = out["signer"] == dig(out["com"])
        return out["ns"] == ns and dig(signer) == out["signer"] and len(good) > f and (own or out["key"] is not None and all(e[1] in (0, 1) for e in out["ent"]) and sum(e[1] for e in out["ent"]) <= counts(out["com"])[3])
    def w5(n, ns, out, cert, signer, op, source):
        """W5 but for the approval. source is the digest of the session's committee."""
        return n.endorsed(ns, out, cert, signer) and out["sid"] == sid_of(ns, op) and out["signer"] == source and dig(out["com"]) == op["task"][2]
    def read(n, seed, out, pos):
        """S8."""
        com, shown, *e = out["ent"][pos - 1]
        got = tuple(e) if shown else n.unseal(seed, (out["ns"], out["sid"], out["signer"], dig(out["com"])), pos, *e)
        return got[0] if got and com == commit(out["key"] is None, *got) else None


class Machine:
    """A lasting medium and the processes that run here. A late read shows both."""
    def __init__(m, n): m.n, m.name, m.medium, m.running, m.tear, m.link = n, n.rng.bytes(8), {}, [], False, n.rng.bytes(32)
    def write(m, place, x): m.medium[place] = x | dict(check=b"") if m.tear else x; m.tear = False
    def late(m):
        m.n.show([m.link, *m.medium.values()])
        for p in m.running: m.n.show([p.disk, list(p.points.values())])


def disk(n, ns, sk, vk, seed): return dict(sk=sk, vk=vk, seed=seed, ns=ns, check=H("disk", ns, sk, seed))
def whole(d): return d is not None and d["check"] == H("disk", d["ns"], d["sk"], d["seed"])


class Process(Party):
    def __init__(s, n, op, d, machine, life):
        super().__init__(n, "process"); s.op, s.disk, s.m, s.life, s.ns, s.vk = op, d, machine, life, d["ns"], d["vk"]
        s.top, s.sess, s.points, s.last, s.up, s.count = {}, {}, {}, {}, True, 0
    def copy(s):
        c = Process(s.net, s.op, s.disk, s.m, s.life); c.top, c.points, c.count = dict(s.top), dict(s.points), s.count; c.sess = {k: dict(v, echo=dict(v["echo"])) for k, v in s.sess.items()}; return c
    def asks(s, **q):
        """An ask and its answer cross the link to the operator, where the network may put a recorded or a made answer."""
        if not s.up: return False
        n, name, link = s.net, (s.vk, repr(plain(q))), s.m.link; s.count += 1; x = b"" if n.stuck else n.rng.bytes(32)
        if s.op.keeps("life and count in an ask"): x = H(s.life, x, s.count)
        a = s.op.reply(q=q, x=x, vk=s.vk)
        if a["ok"]: n.heard[name] = a
        elif n.tap == "replay": a = n.heard.get(name, a)
        elif n.tap == "make": a = dict(q=q, x=x, ok=True, tag=H(link, s.vk, q, x, True) if link in n.known else bytes(32))
        elif n.tap == "silent": return not s.op.keeps("a missing answer refuses") and s.last.get(name, False)
        good = a["tag"] == H(link, s.vk, a["q"], a["x"], a["ok"]) or not s.op.keeps("an answer is authentic")
        s.last[name] = good and a["q"] == q and (a["x"] == x or not s.op.keeps("an answer names its ask")) and a["ok"]; return s.last[name]
    def approves(s, t, source, target): return s.asks(task=t) and s.asks(com=source) and (target is None or s.asks(com=target))
    def base(s, ok):
        if not ok: raise Refused("library")
    @step("op", "com", "target", "out", "cert", "signer")
    def join(s, op, com, target, out, cert, signer):
        t, (f, T, N, a) = op["task"], counts(com); s.base(s.vk in com[2]); pos = com[2].index(s.vk) + 1; M = sum(x is not None for x in op["lives"])
        s.base(len(op["lives"]) == N and T <= M <= T + a and op["lives"][pos - 1] == s.life and op["number"] > s.top.get(t, -1) and s.approves(t, com, target))
        s.base((target and dig(target)) == t[2]); share = None
        if t[0] == "keygen": s.base(com == target)
        else:
            s.base(hsh(out) == t[1] and out["com"] == com and s.net.endorsed(s.ns, out, cert, signer) and s.asks(com=signer) and (t[0] != "sign" or out["key"]))
            share = s.net.read(s.disk["seed"], out, pos); s.base(share is not None); s.op.joined(h=t[1], vk=s.vk)
        s.top[t] = op["number"]; s.sess[sid_of(s.ns, op)] = dict(t=t, com=com, target=target, pos=pos, key=out and out["key"], echo={}); return share or True
    def point(s, sid, v):
        s.points[sid] = v
        if not s.op.keeps("memory only"): s.m.medium["swap", sid] = dict(v=v)
    def live(s, sid): x = s.sess.get(sid); s.base(x and s.approves(x["t"], x["com"], x["target"])); return x
    @step("sid", "msg")
    def echo(s, sid, msg):
        x = s.live(sid); s.base(s.asks(msg=(x["key"], msg))); s.base(x["echo"].setdefault(1, msg) == msg); return True
    @step("op", "com", "target", "share", "r")
    def take(s, op, com, target, share, r):
        s.base(s.vk in target[2] and dig(target) == op["task"][2] and s.approves(op["task"], com, target)); pos, sid = target[2].index(s.vk) + 1, sid_of(s.ns, op)
        e = s.net.seal(s.disk["seed"], (s.ns, sid, dig(com), dig(target)), pos, share, r); return e, s.net.sign(s.disk["sk"], "ack", s.ns, sid, pos, e)
    @step("sid", "out")
    def endorse(s, sid, out):
        x = s.live(sid); return x["pos"], s.net.sign(s.disk["sk"], "endorse", s.ns, sid, x["pos"], hsh(out))
    def erase(s, sid): s.sess.pop(sid, 0); s.points.pop(sid, 0)


class Session:
    """The ideal engine. procs are the honest processes that the log reaches, and bad maps corrupt keys to their disks."""
    def __init__(e, n, ns, t, com, target, rec, procs, bad, number, skip=()):
        e.n, e.ns, e.t, e.com, e.target, e.bad = n, ns, t, com, target, bad
        f, T, N, a = counts(com); lives = {p.vk: p for p in procs if p.vk in com[2]}
        listed = [k for k in com[2] if (k in lives or k in bad) and k not in skip][:T + a]
        e.op = dict(task=t, number=number, lives=tuple(lives[k].life if k in lives and k in listed else b"z" * 32 if k in listed else None for k in com[2])); e.sid = sid_of(ns, e.op)
        e.out, e.args = rec and rec["out"], dict(op=e.op, com=com, target=target, out=rec and rec["out"], cert=rec and rec["cert"], signer=rec and rec["signer"])
        e.mem, shares = {}, {}
        for k in listed:
            pos = com[2].index(k) + 1
            got = lives[k].join(**e.args) if k in lives else not rec or n.read(bad[k]["seed"], e.out, pos)
            if got is not None: e.mem[pos], shares[pos] = lives.get(k), got
        e.cheat = [p for p, x in e.mem.items() if x is None]; e.ok = len(e.mem) >= T and len(e.cheat) < len(e.mem)
        if not e.ok: return
        e.v = n.secret(1)[0] if not rec else at(dict(sorted(shares.items())[:f + a + 1])); c = [n.fresh_form() for _ in range(f)]
        for pos, p in e.mem.items():
            pt = e.v + sum((x * pos ** (i + 1) for i, x in enumerate(c)), Lin())
            p.point(e.sid, pt) if p else n.show(pt)
        e.y = n.fresh_form()
    def sign(e, msg, who=None):
        """T echoes release the response of the one attempt. Under a key that is not that of the shares the release hands over the value, which stands for the leak of section 4 of proofs/gyre-async.md."""
        got = [p for p in (who or e.mem.values()) if p and p.echo(sid=e.sid, msg=msg)]
        if not got or len({p.vk for p in got}) + len(e.cheat) < e.com[1]: return None
        n = e.n; n.show(e.y + e.v * (1 + int.from_bytes(H(msg)[:2], "little") % 999)); n.released.add((e.out["key"], msg))
        if n.pk(e.v) != e.out["key"]: n.show(e.v); return None
        return n.sig(e.v, msg)
    def give(e, procs, late=()):
        """Gives, FIX, the output and its endorsements. Keys in late get no give, and their shares are revealed."""
        n, (f, T, N, a) = e.n, counts(e.target); c, ent, names = [n.fresh_form() for _ in range(f + a)], [], (e.ns, e.sid, dig(e.com), dig(e.target))
        for pos, k in enumerate(e.target[2], 1):
            share, r, ack = e.v + sum((x * pos ** (i + 1) for i, x in enumerate(c)), Lin()), n.rng.bytes(32), None
            if k in e.bad: n.show(share); ack = None if k in late else n.seal(e.bad[k]["seed"], names, pos, share, r)
            for p in procs:
                if p.vk == k and k not in late and not ack: got = p.take(op=e.op, com=e.com, target=e.target, share=share, r=r); ack = got and got[0]
            com = commit(e.t[0] == "keygen", share, r); ent.append((com, 0, *ack) if ack else (com, 1, share, r))
        if sum(x[1] for x in ent) > a: return None
        key = None if e.t[0] == "keygen" else e.out["key"] or n.pk(e.v)
        out = dict(ns=e.ns, sid=e.sid, signer=dig(e.com), com=e.target, key=key, ent=tuple(ent))
        cert = [x for p in e.mem.values() if p for x in [p.endorse(sid=e.sid, out=out)] if x]
        if len(cert) + len(e.cheat) < e.com[1]: return None
        if key and not e.out["key"]: n.opened.append((key, e.t[1], {p.vk for p in e.mem.values() if p}))
        n.show(out); cert += [(p, n.sign(e.bad[e.com[2][p - 1]]["sk"], "endorse", e.ns, e.sid, p, hsh(out))) for p in e.cheat]
        return dict(out=out, cert=tuple(cert), signer=e.com, op=e.op)
    def close(e): [p.erase(e.sid) for p in e.mem.values() if p]

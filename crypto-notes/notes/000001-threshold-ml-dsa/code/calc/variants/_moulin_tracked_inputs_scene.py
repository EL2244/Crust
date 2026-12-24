"""Groups, runs and tests of success for the plays of moulin_tracked_inputs_toy.py. An adversary reads messages, statements of proofs and corrupt processes only."""
from _moulin_tracked_inputs_lead import *

MSG = b"approved"


class Group:
    def __init__(K, net, N, T, C=(), hosts=None, approve=True):
        K.net, K.N, K.T, K.C, K.hosts = net, N, T, set(C), hosts or {j: Host(net, j in C) for j in range(1, N + 1)}
        K.desc, K.good, K.called = dict(T=T, set="small", keys=[h.vk for h in K.hosts.values()]), [j for j in K.hosts if j not in C], None
        for h in K.hosts.values():
            h.record |= {H(K.desc)} if approve else set()

    def lie(K, j=None, **lies):
        K.hosts[j or min(K.C)].lies = {a.replace("_", " "): f for a, f in lies.items()}
        return K

    def lead(K, corrupt=True, accepted=True, **tweak):
        l = Lead(K.net, corrupt, {H(K.desc)}, {j: h.link for j, h in K.hosts.items()}, {h.vk: h.link for h in K.hosts.values()}, K.called)
        l.tweak = {(int(a[1:]), "each") if a[0] == "e" else int(a[1:]) if a[0] == "r" else a: f for a, f in tweak.items()}
        for h in K.hosts.values():
            h.leads |= {l.key} if accepted else set()
        return l

    def generate(K, make=None, starts=1, tries=30, who=None):
        """Runs key generations until one ends, or until one fails for another reason than the key test."""
        for _ in range(tries):
            l = K.last = (make or K.lead)()
            for h in K.hosts.values():
                h.starts = max(h.starts, starts)
            if l.run_(who() if who else {j: Signer(h) for j, h in K.hosts.items()}, dict(kind="key", group=K.desc, lead=l.key, fresh=l.fresh())):
                K.data, K.s = l.result, l.eng().val["s"]
                return l
            if 3 not in l.R or 5 in l.M and any(m and "entry" in m for m in l.M[5].values()) or l.named or l.silent:
                return None

    def acknowledge(K, data=None):
        K.data = data or K.data
        [Signer(h).write(data=K.data, index=j) for j, h in K.hosts.items()]
        K.acks = [Signer(h).back(name=group_name(K.data), data=K.data, index=j) for j, h in K.hosts.items()]
        for j in K.C:
            K.acks[j - 1] = (K.net.sign(K.hosts[j].sk, "ack", group_name(K.data)),)
        if all(K.acks):
            K.name(group_name(K.data))
        return all(K.acks)

    def name(K, name, msg=MSG):
        """The applications, and the caller of each later coordinator, name this group."""
        K.called = name
        for h in K.hosts.values():
            h.group = name
            h.approved.add((name, b"", msg))

    def applied(K, acks):
        """The application of each honest party takes the group name as a verifier does, from the store of its party and these acknowledgements."""
        for j in K.good:
            took = Verifier(K.net, H(K.desc)).take(data=K.hosts[j].store[K.data["name"]]["data"], acks=acks)
            K.hosts[j].group = took and took["name"]

    def born(K, make=None): return K.generate(make) and K.acknowledge() and K

    def batch(K, l, S=None, data=None, who=None, **req):
        S = S or tuple(sorted((K.good[:1] + sorted(K.C) + K.good[1:])[:K.T]))
        who = who or {j: Signer(K.hosts[j]) for j in sorted(set(S))}
        if not (l.load(data or K.data, K.acks) and all(p.load(data=data or K.data, acks=K.acks, index=j) for j, p in who.items())):
            return None
        return l.run_(who, dict(dict(kind="batch", group=l.group["name"], S=S, lead=l.key, fresh=l.fresh()), **req)) and l

    def truth(K, l, a):
        """The true scalar and the true bit of an attempt, under the parameter set of the description."""
        L, v, par = l.L, l.eng().val, l.L.sets[K.desc["set"]]
        true = (L.form(l.last["pick"], L.star(par["g"], v["x"][a], K.s), times(L.gamma(K.s), par["g"][0] ** 2)) + v["er"][a]) % P
        return true, L.admitted(par, int(true))[v["r"][a] // L.width]

    def bent(K, l, hook=lambda r, x: x):
        """A response of an honest party opened on a false scalar or on a rejection."""
        for a in l.live() if l else ():
            l.session(a, MSG, hook=hook)
            if set(l.last.get("z", ())) - K.C:
                true, b = K.truth(l, a)
                if true != l.last["in"]["v"][0] or not b:
                    return True

    def false_t(K): return K.acknowledge() and not same(K.data["pub"]["t"], K.net.L.image(K.data["pub"]["rho"], K.s))

    def points(K, who):
        """The shares of s modulo P and of s1 modulo q that these hosts load."""
        L, out = K.net.L, {}
        for j in who:
            p = Signer(K.hosts[j])
            p.corrupt = True
            p.load(data=K.data, acks=K.acks, index=j)
            s, _, s1 = cut(L, p.point)
            out[j] = ((s + K.data["pub"]["shift"]["s"]) % P, (s1 + centre(K.data["pub"]["shift"]["s"][:L.n1], P)) % Q)
        return out

    def is_key(K, x, m=P): return same(I(x) % m, K.s[:len(x)] % m)
    def escaped(K, l): return not (l.named | l.silent) & K.C
    def framed(K, l): return bool(l.named - K.C)


def join(pts, m): return add((mul(x, weight(pts, j, m), m) for j, x in pts.items()), m)
def bump(x, at=0, by=1, m=P):
    x = I(x).copy()
    x.flat[at] = (x.flat[at] + by) % m
    return x
def kernel(rows, m=P): return solve(rows, [0] * len(rows), m)[1][-1]
def divide(L, z, c): return np.concatenate([solve(np.array([conv(c, e, Q) for e in np.eye(L.n, dtype=np.int64)]).T, u, Q)[0] for u in L.polys(z)])


def shadow(l, j, seed, upto):
    """The state of party j after reply upto, from its open seed."""
    p = Signer(None, l.net)
    p.corrupt = False
    p.setup(l.req, l.desc)
    p.i, p.group, p.open, p.sent, p.n = j, l.group, seed, l.M[1][j], 1
    for n in range(1, upto + 1):
        p.next(wire(l.log[j][n]))
    return p


def with_others(K, l, j, part, field=0):
    """True if L_j times the share of j, with the shares of the cheaters in S, gives the key."""
    m, pts = (P, Q)[field], K.points(set(l.S) & K.C)
    return K.is_key(add([part] + [mul(x[field], weight(l.S, c, m), m) for c, x in pts.items()], m), m)

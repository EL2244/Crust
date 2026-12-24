"""What the plays on the pairing and the keys of Flurry share: corrupt hosts, what known pair keys give, duties of hosts around stores and replies, and an honest coordinator that names senders.

known[j, l] is the key that place j holds for place l, as far as the adversary has it. A dealer's padded points are public, so T known keys of a dealer give its polynomial.
"""
import hmac

import _flurry_rules as rules
from _flurry_rules import *

ZERO = np.zeros((L, 256), np.int64)


class Lax:
    """The net as a corrupt host sees it. Values are formed as by all others, and no named test refuses."""
    def __init__(n, net): n.net, n.refused, n.fresh, n.keeps, n.base = net, [], net.fresh, net.keeps, net.base
    def need(n, rule, ok): pass


def keep_tag(n, k, i, stmt, F, share):
    """The tag keep, with one more name: the share may be left out too."""
    return G("keep", k + b(i) + part(n, "keep names the statement", stmt) + part(n, "keep names the digests", F) + part(n, "keep names the share", pack(share, 23))).read(32)
rules.keep_tag = keep_tag


class Keeper(Host):
    """A host with the duties of section 3 on the reply to Pair, the test of the list at a request for an offer, and one step in a late form."""

    def listed(h, at):
        h.net.need("makers test the identity keys", len(set(h.lst.key.values())) == h.lst.N)
        super().listed(at)

    @step
    def serve_pair(h, claims):
        n = h.net
        if "reply" in h.disk:
            lst, reply = h.disk["reply"]
            n.need("a stored reply leaves only on claims for its list", len(claims) == 3309 * (lst.N - h.i) and all(stock(lst.key[j], lst.lid + b(j), s, PAIR) for j, s in zip(lst.all[h.i:], cut(claims, 3309))))
            n.need("a stored reply is tested before it leaves", true_row(lst, h.i, reply))
            return reply
        if (reply := h.pair(claims)) is None: return None
        h.disk["reply"] = (h.lst, reply)
        if not n.keeps("state and reply and record are written before the reply leaves"):
            h.mem.late = (h.disk.pop("reply"), h.disk.pop(("wait", h.lst.lid)))
            h.passed.discard(("pair", h.lst.lid))
        return reply
    def settle(h):
        """The write that was put off."""
        if late := vars(h.mem).pop("late", None): h.disk["reply"], h.disk["wait", h.lst.lid] = late; h.passed.add(("pair", h.lst.lid))
    def crash(h): h.mem = Obj(epoch=h.mem.epoch + 1, count=0, K=None, states={}, approved=[])

    @step
    def asked(h, by, state, lid):
        h.net.need("a request for an offer names the list", lid == h.lst.lid)
        return h.offer(by, state)

    @step
    def finish_late(h, by, state, request, total):
        """Finish in a form that takes the sum again, after the openings."""
        h.net.need("the sum is fixed at open", total == h.find(by, state, "opened").total)
        h.mem.states[state].total = total
        return h.finish(by, state, request)


def true_row(lst, i, row):
    return len(row) == 4877 * (lst.N - i) and all(stock(lst.key[i], lst.lid + b(i, j) + m[:1568], m[1568:], PAIR) for j, m in zip(lst.all[i:], cut(row, 4877)))
def hosts(net, N=5, bad=(1, 2), counts=False): return {i: Keeper(Lax(net)) if i in bad else Keeper(net, counts) for i in range(1, N + 1)}
def group(net, T=3, N=5, bad=(1, 2), counts=False, **more): return Group(net, T, N, bad, more.pop("hosts", None) or hosts(net, N, bad, counts), **more)
def refused(net, f):
    """Runs a test that stands outside a step. It gives None at a refusal."""
    try: return f()
    except Refused as e: net.refused.append(e.args[0])


# ---- what known pair keys give ----
def both_ends(i, keys): return {x: k for j, k in keys.items() for x in ((i, j), (j, i))}
def on_disk(lst, store): return dict(zip(lst.all, cut(store[65:-32], 32)))
def held(g): return {x: k for c in g.bad for x, k in both_ends(c, g.host[c].mem.K).items()}
def everything(g):
    """For judges: all keys of all hosts."""
    return {(i, j): k for i, h in g.host.items() for j, k in h.mem.K.items()}
def padded_points(lst, j, offer): return dict(zip([x for x in lst.all if x not in free(j, lst)], cut(offer[4480:], 3680)))
def point(net, lst, j, offer, known, x=0):
    """The value at x of the polynomial that dealer j dealt in this offer, from T known keys, or None."""
    sent, at = padded_points(lst, j, offer), [l for l in lst.all if (j, l) in known][:lst.T]
    if len(at) < lst.T: return None
    value = lambda l: deal(net, known[j, l], lst.lid, j, l, offer[:64]) + (unpack(sent[l], 23) if l in sent else 0)
    return sum(w * (value(l) % Q) % Q for w, l in zip(weights(at, x), at)) % Q
def value_at(g, k, known, x=0, a=None):
    """The first part of the key (x = 0) or the share of place x."""
    got = [point(g.net, g.lst, j, o, known, x) for j, o in zip(k.D, k.offers)]
    return None if any(v is None for v in got) else sum(X(e, v) for e, v in zip(a or k.a, got)) % Q
def breaks(g, k, known): return bool(k) and forged(g, k.cert, value_at(g, k, known))
def ciphertext(lst, rows, j, i): return cut(rows[j], 4877)[i - j - 1][:1568]
def puppet(g, i, keys):
    """The adversary plays place i with the keys that it has, and with no identity key of this place."""
    h = Keeper(Lax(g.net)).supply(g.lst, i, g.domain)
    h.mem.K = {j: keys.get(j) or g.net.fresh(32) for j in g.lst.all}
    return h
def with_hosts(g, more, bad):
    other = copy.copy(g)
    other.host, other.bad = g.host | more, tuple(bad)
    return other


# ---- keys of the adversary's own ----
def own_key(net, domain=DOMAIN):
    st = G("adversary", net.fresh())
    s1, s2 = Draw(st, F_.US1, L), Draw(st, F_.US2, K)
    return s1, (matvec(A_of(domain), s1) + s2) % Q
def vouched(lst, D, pk, signers, terms=TERMS, kid=bytes(64)):
    """A certificate from functions that sign a statement, one for each of T places."""
    got = [f(statement(lst, D, kid, pk, terms)) for f in signers.values()]
    return None if None in got else enc(D) + kid + pk + terms + bytes(signers) + b"".join(got)
def signer(sk): return lambda stmt: R.MLDSA_Sign(sk, stmt, VOUCH, bytes(32))
def pad_of(lst, i, op): return R.padded("share", lst.lid + b(i) + op, 23)[1]
def open_request(lst, D, F, salt, total, terms=TERMS): return enc(D) + F + salt + total + lst.lid + terms


def plant(g, D, state, offers, ops, who=None, late=False):
    """A false sum strips the pad of each maker whose opening is known, and puts a key of the adversary in place of their pieces. It gives the key, its known part, the rotations and the certificate."""
    net, lst, who = g.net, g.lst, who or g.host
    F, salt, (s1, t) = b"".join(o[:64] for o in offers), net.fresh(32), own_key(net, g.domain)
    a = turn(kid := key_id(lst, D, F, salt, TERMS), D)
    false = lambda ops: pack((t + sum(X(e, pad_of(lst, i, ops[i]) if ops.get(i) else unpack(o[64:4480], 23)) for e, i, o in zip(a, D, offers))) % Q, 23)
    total = false(ops)
    replies = [who[i].open("lead", state, open_request(lst, D, F, salt, total)) for i in D]
    if None in replies: return None
    opened = b"".join(r[:48] for r in replies)
    ask = lambda i, sent: opened + to(i, D, sent) + pack(ZERO, 23)
    if late:  # the openings are out, and corrupt makers tag the new sum
        total = false(dict(zip(D, cut(opened, 48))))
        tags = [b"".join(agree(net, who[j].mem.K[i], kid, j, i, total) for i in D if i != j) if j in g.bad else r[48:] for j, r in zip(D, replies)]
        done = {i: who[i].finish_late("lead", state, ask(i, tags), total) for i in D}
    else: done = {i: who[i].finish("lead", state, ask(i, [r[48:] for r in replies])) for i in D}
    pk = key_of(g.domain, unpack(total, 23) - sum(X(e, pad_of(lst, i, op)) for e, i, op in zip(a, D, cut(opened, 48))))
    good = bytes(i for i in D if done[i])[:lst.T]
    return Obj(s1=s1, a=a, pk=pk, cert=enc(D) + kid + pk + TERMS + good + b"".join(done[i][:3309] for i in good) if len(good) == lst.T else None)


# ---- sessions beside T - 1 corrupt signers ----
def bare(g, k, s, i, share):
    """True if the response of signer i, less the known masks and c times this weighted share, is as short as a nonce."""
    return i in s.z and R.size(centre((g.unmask(k, s, i) - mul(s.ch[3], weights(s.S)[s.S.index(i)] * share % Q)) % Q, Q)) < 1 << 18
def drain(g, k, i, share=None, cap=400):
    """Sessions of signer i beside the corrupt signers until it refuses. It gives the sessions that it answered, on this share if one is named."""
    S, out = bytes(sorted((*g.bad, i))), []
    while len(out) < cap and (s := g.session(k, S, b"approved %d" % len(out))):
        if i in s.z and (share is None or bare(g, k, s, i, share)): out.append(s)
        elif i in s.z: break
    return out
def leak(sessions): return sum((np.abs(at_roots(s.ch[3])) ** 2 for s in sessions), np.zeros(256))
def hand_over(g, k, i, giver, state, inv):
    """The state of one process gives its whole ledger to a new state of the same party."""
    amt = int(giver.secret(state).ledger.min())  # ledgers are public
    entry = g.give(k, i, state, i, inv, amt, giver)
    return entry and g.host[i].take(k.by, k.at[i], inv + entry)


class Lead:
    """An honest coordinator of key generation. Each reply comes with a tag under a key of the link, and wire() is the network."""
    def __init__(c, g, wire=lambda at, i, reply: reply):
        c.g, c.net, c.wire, c.named, c.link = g, g.net, wire, set(), {i: g.net.fresh(32) for i in g.host}
    def tag(c, i, name, x): return hmac.digest(c.link[i], part(c.net, "replies are bound to their requests", name.encode()) + b"|" + x, "sha256")
    def get(c, at, i, name, x):
        x, tag = c.wire(at, i, (x, c.tag(i, name + at, x))) if x else (None, None)
        return x and refused(c.net, lambda: c.net.need("replies are authentic", tag == c.tag(i, name + at, x)) or x)
    def key(c, D):
        g, lst, name = c.g, c.g.lst, c.g.name()
        offers = [c.get("offer", i, name, g.host[i].asked("lead", name, lst.lid)) for i in D]
        if None in offers: return None
        F, salt = b"".join(o[:64] for o in offers), c.net.fresh(32)
        a = turn(kid := key_id(lst, D, F, salt, TERMS), D)
        total = pack(sum(X(e, unpack(o[64:4480], 23)) for e, o in zip(a, offers)) % Q, 23)
        replies = [c.get("open", i, name, g.host[i].open("lead", name, open_request(lst, D, F, salt, total))) for i in D]
        c.named |= {i for i, r, o in zip(D, replies, offers) if r and R.padded("share", lst.lid + b(i) + r[:48], 23)[0] != o[:64]}
        if None in replies or c.named: return None
        ops = b"".join(r[:48] for r in replies)
        pk = key_of(g.domain, unpack(total, 23) - sum(X(e, pad_of(lst, i, op)) for e, i, op in zip(a, D, cut(ops, 48))))
        sent = [padded_points(lst, j, o) for j, o in zip(D, offers)]
        e = lambda i: pack(sum((X(x, unpack(d[i], 23)) for x, d in zip(a, sent) if i in d), ZERO) % Q, 23)
        done = {i: c.get("finish", i, name, g.host[i].finish("lead", name, ops + to(i, D, [r[48:] for r in replies]) + e(i))) for i in D}
        c.named |= {i for i, d in done.items() if d and not stock(lst.key[i], statement(lst, D, kid, pk, TERMS), d[:3309], VOUCH)}
        return done

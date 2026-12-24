"""Parts of helped_quantum_inputs.py: a process of key generation, and a signer."""
from _helped_quantum_parties import *


class Process(Role):
    """One party in one key generation. The caller gives the task and the committee. Helper j is party j, and holder i is party i (setting A) or M + i (setting B)."""

    def __init__(s, host, task, com, place=None):
        Role.__init__(s, host, "process")
        s.task, s.com, s.M, s.h, s.N, s.T, s.A = task, com, len(com["helpers"]), com["h"], len(com["holders"]), com["T"], com["helpers"] == com["holders"]
        s.all = com["helpers"] + ([] if s.A else com["holders"])
        s.me, s.sent = s.all.index(host.ek) if host.ek in s.all else place, False      # start tests a place that was told
        s.peers, s.helps, s.holds = [p for p in range(len(s.all)) if p != s.me], s.me < s.M, s.A or s.me >= s.M
        s.first = 0 if s.A else s.M      # the number of holder 0 among the parties
        host.work.append(s)

    under_way = property(lambda s: bool(s.at) and s.at < (8 if s.helps else 4))

    def G(s, label, secrets, *public, **k): return s.net.G(s.host, label, secrets, *public, **k)

    def encaps(s, ek, step, p): return s.net.encaps(ek, s.G("link-coins", (s.coins, s.host.own), ek, step, p))

    def key(s, label, p, mine, theirs, told):
        """mine and theirs are pairs of a ciphertext and its secret."""
        lo, hi = (mine, theirs) if s.me < p else (theirs, mine)
        if s.com["form"]["links"] == "plain":
            return s.G(label, (lo[1], hi[1]), s.name, min(s.me, p), max(s.me, p))
        a = mine[0] if told is None or s.keeps("own ciphertext") else told[p][0]
        b = theirs[0] if told is None or s.keeps("peer ciphertext") else told[p][1]
        cts = (a, b) if s.me < p or not s.net.keeps("order") else (b, a)
        return s.G(label, (lo[1], hi[1]), *((s.name,) if s.net.keeps("name in links") else ()), min(s.me, p), max(s.me, p), cts)

    @step()
    def start(s):
        c, disk = s.com, s.host.disk
        s.form(s.at == 0 and len(set(s.all)) == len(s.all) and s.M >= 2 and 2 * s.h < s.M and 1 <= s.T <= s.N and (not s.A or s.h == s.T - 1) and (s.corrupt or s.task not in disk["runs"]))
        s.need(own_place=s.all[s.me] == s.host.ek)
        s.need(one_form=s.host.form in (None, c["form"]))      # the host's note beside its lasting key, which no restart sets back
        s.at, s.host.form = 1, s.host.form or c["form"]
        disk["runs"].add(s.task)
        s.shape = (s.N, s.T, s.M, s.h, s.A) + ((repr(c["form"]),) if c["form"] != BASE and s.net.keeps("form in shape") else ())
        s.name, s.seed = H("keygen", s.task, s.shape, H("parties", s.all)), s.host.seed("run")
        both = (s.seed, s.host.own)
        s.private, s.fresh_sk, s.coins = (s.G(x, both, s.name) for x in ("private", "link-seeds kem", "link-seeds coins"))
        if s.net.short:      # private seeds of a few bits, for the plays that search
            full, s.private = s.private, (int.from_bytes(s.private, "little") % (1 << s.net.short)).to_bytes(32, "little")
            s.net.rule((full,), s.private)
        s.K, s.fresh_ek = nums(NS + 1, s.G("values", both, s.name), s.host.lie.get("K")), flow(32, "kem", s.fresh_sk)
        s.net.sks[s.fresh_ek] = s.fresh_sk
        s.mine = {p: s.encaps(s.host.lie.get(p, s.all[p]), 0, p) for p in s.peers}
        return dict(fresh=s.fresh_ek, cts={p: x[0] for p, x in s.mine.items()})

    def link(s, a, b, keys, ct): return s.G("link", (s.pair[a + b - s.me],), a, b, s.name, keys, ct)

    @step("cts", "fresh", "told?")
    def links(s, cts, fresh, told=None):
        s.turn(1), s.form(set(cts) == set(fresh) == set(s.peers) and all(len(x) == 32 for x in [*cts.values(), *fresh.values()]))
        s.pair = {p: s.key("pair", p, s.mine[p], (cts[p], s.host.decaps(cts[p])), told) for p in s.peers} | {s.me: s.private}
        s.theirs, s.mine = fresh, {p: s.encaps(fresh[p], 1, p) for p in s.peers}
        return {p: (x[0], s.link(s.me, p, (s.fresh_ek, fresh[p]), x[0])) for p, x in s.mine.items()}

    def pad(s, use, a, b, count): return nums(count, "forms", s.run[a + b - s.me], s.name, use, a, b)
    def drawn(s, i): return [(i + u) % s.M for u in range(1, s.h + 1)]

    @step("links", "told?")
    def deal(s, links, told=None):
        s.turn(2), s.form(set(links) == set(s.peers) and all(m == s.link(p, s.me, (s.theirs[p], s.fresh_ek), ct) for p, (ct, m) in links.items()))
        s.run = {p: s.key("run", p, s.mine[p], (ct, s.net.decaps(s.fresh_sk, ct)), told) for p, (ct, _) in links.items()}
        s.run[s.me] = s.G("run-self", (s.host.own,), s.name)
        if not s.holds:
            return {}
        at = {0: s.K} | {j + 1: s.pad(0, s.me, j, NS + 1) for j in s.drawn(s.me)}
        s.Kown = through(at, s.me + 1) % PRIME
        return {j: (through(at, j + 1) + s.pad(2, s.me, j, NS + 1)) % PRIME for j in range(s.M) if j != s.me and j + 1 not in at}

    def batch(s, word, draws, products=()):
        task = H("keygen-batch", s.name, word)
        number = (s.me,) if s.com["form"]["runs"] == "named" and s.net.keeps("number in seed") else ()
        rec = dict(M=s.M, h=s.h, me=s.me, form=s.com["form"], name=s.name)
        return Batch(s.host, rec, {j: s.run[j] for j in range(s.M)}, s.name, task, s.G("nonce-seed", (s.seed,), task, *number), draws, products)

    @step("dealt")
    def take(s, dealt):
        s.turn(3)
        who = range(s.first, s.first + s.N)
        s.form(s.helps and set(dealt) == {i for i in who if i != s.me and s.me not in s.drawn(i)} and all(len(x) == NS + 1 for x in dealt.values()))
        s.points = [s.Kown if i == s.me else (dealt[i] - s.pad(2, i, s.me, NS + 1)) % PRIME if i in dealt else s.pad(0, i, s.me, NS + 1) for i in who]
        s.circuit = s.batch("circuit", 2 * NS)
        return True

    def seal(s, a, b, stage, *x): return s.G("seal", (s.pair[a + b - s.me],), a, b, s.name, stage, x)

    @step()
    def public(s):
        s.turn(4), s.form(s.circuit.at == 5)
        s.s1, s.dg, s.sent = s.circuit.out[:NS], H("keygen-common", s.name, s.circuit.dg), True
        s.t = s.s1 * nums(NS, "A") + s.circuit.out[NS:]
        return dict(t=s.t, macs={j: s.seal(s.me, j, 1, s.dg, s.t) for j in range(s.M) if j != s.me})

    @step("lists", "macs")
    def products(s, lists, macs):
        s.turn(5)
        s.form(len(lists) == s.M and (lists[s.me] == s.t).all() and all(macs.get(j) == s.seal(j, s.me, 1, s.dg, lists[j]) for j in range(s.M) if j != s.me))
        low = {j + 1: lists[j] for j in range(s.h + 1)}
        s.form(all((through(low, j + 1) == lists[j]).all() for j in range(s.M)))
        s.pk, s.dg = through(low, 0), H("keygen-common", s.dg, lists)
        s.second = s.batch("products", 0, np.concatenate([k[1:] * s.s1 for k in s.points]))
        return True

    def mask(s, use, a, i, count): return s.net.S(s.host, "forms", s.run[a + i - s.me], count, a, i, s.name, use)

    @step()
    def last(s):
        s.turn(6), s.form(s.second.at == 5)
        s.dg = H("keygen-common", s.dg, s.second.dg)
        s.kid, s.share = H("kid", s.name, s.dg, s.shape, s.pk), np.concatenate([s.s1, s.second.kept])
        out = dict(echo={j: s.seal(s.me, j, 2, s.kid) for j in range(s.M) if j != s.me})
        if not s.A:
            n = len(s.share)
            at = {i + 1: s.mask(3, s.me, s.M + i, n) for i in range(s.T)}
            masked, sent = s.share - through(at, 0), {i: through(at, i + 1) + s.mask(4, s.me, s.M + i, n) for i in range(s.T, s.N)}
            out |= dict(pk=s.pk, dg=s.dg, masked=masked, sent=sent, macs={i: s.seal(s.me, s.M + i, 3, s.kid, s.pk, masked, sent.get(i)) for i in range(s.N)})
        return out

    def keep(s):
        body = dict(kid=s.kid, me=s.me - s.first * (not s.helps), form=s.com["form"], name=s.name, M=s.M, h=s.h, N=s.N, T=s.T, pk=s.pk, K=s.K,
                    helpers={j: s.pair[j] for j in range(s.M)}, holders={i: s.pair[s.first + i] for i in range(s.N)})
        s.host.store(body | (dict(points=s.points) if s.helps else {}) | (dict(share=s.share) if s.holds else {}))
        return s.kid

    @step("echo")
    def helper_end(s, echo):
        s.turn(7), s.form(all(echo.get(j) == s.seal(j, s.me, 2, s.kid) for j in range(s.M) if j != s.me))
        return s.keep()

    @step("pk", "dg", "parts")
    def holder_end(s, pk, dg, parts):
        s.turn(3), s.form(not s.helps and len(parts) == s.M)
        s.pk, s.kid, i, n = pk, H("kid", s.name, dg, s.shape, pk), s.me - s.M, NS + NS * s.N
        s.form(all(mac == s.seal(a, s.me, 3, s.kid, pk, masked, sent) and len(masked) == n and (sent is None) == (i < s.T) for a, (masked, sent, mac) in enumerate(parts)))
        s.share = through({a + 1: masked + (s.mask(3, a, s.me, n) if sent is None else sent - s.mask(4, a, s.me, n)) for a, (masked, sent, _) in enumerate(parts)}, 0)
        return s.keep()


def ball(msg, E): return nums(NS, "c", msg, E) % (PRIME - 1) + 1
def lock(d, j, g): return flow(32, "lock", d, j, g)


class Signer(Role):
    """A process on a stored key. Test is left out, so each claim of the right length passes."""

    def __init__(s, host, kid):
        Role.__init__(s, host, "signer")
        s.need(one_process=kid not in host.open)
        s.rec, s.kid, s.approved = host.load(kid), kid, set()
        s.me = s.rec["me"]
        s.issued, (s.live, s.att) = host.disk["counts"].get(s.filed(), 0), getattr(host, "back", {}).pop(kid, (set(), {}))
        host.open[kid] = s

    def filed(s): return (s.kid, s.me) if s.keeps("count filed") else s.kid

    @step("name?")
    def nonce(s, name=None):
        s.need(count_cap=s.issued < WIDTH - 1)
        count = s.issued % WIDTH
        s.issued += s.keeps("count raised")
        s.host.disk["counts"][s.filed()] = s.issued if s.keeps("count first") else s.issued - 1      # else it is stored at the next call
        x = s.net.G(s.host, "signer-nonce", (s.rec["holders"][s.me], s.host.seed("nonce")), s.me, count, *s.named("signer-nonce", told=name), size=64)
        s.live.add(x)
        return x

    @step("rid", "groups", "S", "nonces", "senders", "mac")
    def take(s, rid, groups, S, nonces, senders, mac):
        if not rules(s.rec, groups, S, nonces, senders) or s.me not in S or nonces[S.index(s.me)] not in s.live:
            raise Refused("request")
        s.live.discard(nonces[S.index(s.me)])
        lab, keys = H("label", s.kid, rid, groups, S, nonces, senders), s.rec["helpers"]
        if mac != functools.reduce(xor, (s.net.G(s.host, "mac", (keys[a],), a, s.me, lab, *s.named("mac")) for a in senders)):
            raise Refused("mac")
        for g in groups:
            v = through({a + 1: s.net.S(s.host, "hand-off", keys[a], EACH + len(S), a, s.me, g, *s.named("hand-off", "label kept", lab)) for a in senders}, 0)
            s.att.setdefault((lab, g), []).append(dict(v=v, S=tuple(S), at=1, w=weights([j + 1 for j in S], 0)[S.index(s.me)]))
        return True

    def held(s, lab, group):
        """The first attempt under this name. A later take of the same name waits until round 3 has ended this one."""
        return (s.att.get((lab, group)) or [{}])[0]

    def reply(s, lab, group, stage, ok, *chain):
        a = s.held(lab, group)
        if a.get("at") != stage or not ok:
            raise Refused("round")
        a["at"], a["d"] = stage + 1, H("chain", a.get("d", (lab, group)), chain)
        if stage == 3:
            s.att[lab, group].pop(0)
        return a

    def pad(s, a, count):
        return sum(s.net.S(s.host, "pad", s.rec["holders"][j], count, min(j, s.me), max(j, s.me), *s.named("pad", "chain kept", a["d"])) * (1 if s.me < j else -1) for j in a["S"] if j != s.me)

    @step("lab", "group", "msg")
    def one(s, lab, group, msg):
        a = s.reply(lab, group, 1, s.corrupt or (msg, s.held(lab, group).get("S")) in s.approved, msg)
        a["msg"] = msg
        return a["v"][:1] + s.pad(a, 1)

    @step("lab", "group", "E")
    def two(s, lab, group, E):
        a = s.reply(lab, group, 2, len(E) == 1, E)
        a["E"], a["c"] = E, ball(a["msg"], E)
        return a["v"][1:NS + 1] + s.rec["share"][:NS] * a["c"] * a["w"] + s.pad(a, NS)

    @step("lab", "group", "psi")
    def three(s, lab, group, psi):
        a = s.reply(lab, group, 3, len(psi) == NS, psi)
        seed = s.net.G(s.host, "draw", (s.rec["holders"][s.me],), s.me, *s.named("draw", "digest kept", a["d"]))
        g = int.from_bytes(seed, "little") % PRIME
        s.net.rule((seed,), lock(a["d"], s.me, g))
        sigma = s.rec["share"][NS:].reshape(-1, NS)
        locks = np.array([a["v"][EACH + n] + (sigma[i] * a["c"]).sum() * a["w"] + (i == s.me) * (g - (s.rec["K"] * np.concatenate([a["E"], psi])).sum()) for n, i in enumerate(a["S"])], object)
        return np.concatenate([a["v"][NS + 1:EACH] + s.net.stream(lock(a["d"], s.me, g), NS), locks]) + s.pad(a, NS + len(locks))

"""A small model of names on the lasting engine key (proofs/glaze-lasting-names.md), on the session of _lasting_session.py.

Shares and transfers are dealt. Trees, records, pad keys, heads, complaints, disputes and the review are messages. Products take 10 bits.
The model is small. It has no wait after a refused tag, chain for a block or tossed lane, a head stands for a tag at step 5 and at Check only, and a party holds one session at a time.
A flag stands for erasure. The digest of the session stands for vw, the bounds B3 and H1 are its own, records hash rows on the square in both forms, answers sign the view in place of the link,
and a judge takes the name of an opener as given. With the rule dropped a judge takes an empty leaf, or a step with no test, as a message that fails.
"""
import numpy as np

import _lasting_samples_session as smp
import lasting_pool_toy
from _inputs_kit import H, Party, Refused, flow, step, xor
from _lasting_session import *

BT, BETA1, B3, H1, ROWS, KEY = 10, B1, 5 * B1, 9 * HL, 10, b"signing key"
OPENED = [0, 1, *range(DEG, NS)]  # the squares of the second sample open too, so that lanes weigh all coefficients
BASE = {x for row in lasting_pool_toy.TABLE + lasting_pool_toy.IDLE for x in row[0].split(", ")}  # these rules have their rows in the toy of the base, and each other name needs one here
halves = lambda x: (lambda y: (y[:16], y[16:]))(flow(32, "node", x))
sign = lambda i, j: 1 if j > i else -1
rounded = lambda pf: ((pf * pow(P, -1, Q) % Q << BT) + Q // 2) // Q % 2**BT
stream = lambda key, count, m, *label: res(count, m, "zs", key, label)
last = lambda R, total: Signer.mask(R, total)[:2 * K - 1] if len(R) == 2 * K - 1 else R  # the last value of R follows from its sum


def tree(root, B=B):
    level = [root]
    for _ in range(B):
        level = [y for x in level for y in halves(x)]
    return level


def puncture(root, d, B=B):
    path = []
    for b in reversed(range(B)):
        pair = halves(root)
        root = pair[d >> b & 1]
        path.append(pair[1 - (d >> b & 1)])
    return path


def grow(path, d):
    B = len(path)
    out = [None] * 2**B
    for depth, node in enumerate(path):
        b = B - 1 - depth
        level, at = [node], (d >> b ^ 1) << b
        for _ in range(b):
            level = [y for x in level for y in halves(x)]
        out[at:at + 2**b] = level
    return out


def checked(leafs, total=None):
    """The hash on all marks of a tree and their sum. A missing mark follows from the sum."""
    marks, acc = [x and H("mark", x) for x in leafs], total or bytes(32)
    for m in marks:
        acc = xor(acc, m) if m else acc
    return (H("tree", [m or acc for m in marks]), total or acc)


def keys_on(seeds, dig, diff, count, *label):
    u, t = leaves(seeds, count, *label)
    return (dig * (u + diff) - t) % Q


def root(net, fields): return H("root", sorted(((k if "receiver in the head" not in net.drop or k[0] != "to" else ("to", 0)), H(v)) for k, v in fields.items()))


def head(net, links):
    """The last link of a chain. A link holds step, digest, totals, claims and a root over the fields."""
    out, d = b"", net.drop
    net.met.update(("chain", "digest in the head", "totals in the head", "claims in the head", "receiver in the head"))
    for x in links:
        out = H("link", out if "chain" not in d else 0, x["step"], x["dg"] if "digest in the head" not in d else 0, x["totals"] if "totals in the head" not in d else 0,
                x.get("call") if "claims in the head" not in d else 0, root(net, x["fields"]))
    return out


def setup(net, lie=lambda j, h, rec: rec, old=None):
    """Dealt shares and keys. Trees, rows and records travel as messages. It returns the stores, the secret and the link keys, or None if an honest party does not store.
    The field name holds the name of the store and the sid of its set-up, so both lie in the task. A further set-up keeps the pair keys and link keys of the one that is passed in.
    A corrupt prover gives the check of trees the hashes of its record, or on a net with the field true_trees those of the trees that it sent."""
    st, sk = deal(net)
    g = net.rng
    name = g.bytes(16)
    link = old[2] if old else [net.pair("sig") for _ in range(N + 1)]
    net.met.add("pad key apart")
    for i in range(N):
        st[i].update(name=(st[i]["name"], name), k=old[0][i]["k"] if old else st[i]["k"])
        st[i].update(seal=H("seal", st[i]["name"], st[i]["f"]), sk=link[i][0], vk=[x[1] for x in link], rec={}, path={}, why={},
                     pk={j: k if "pad key apart" in net.drop else H("pad", k, name) for j, k in st[i]["k"].items()})
    for j in range(N):
        recs = {}
        for h in set(range(N)) - {j}:
            roots, dig = [g.bytes(16) for _ in COL], O(g.integers(0, 2**B, COLS))
            seeds = [tree(r) for r in roots]
            u, tag = leaves(seeds, ROWS, "set-up", name, j, h)
            diff = (st[j]["f"].reshape(-1, K).dot(ENC.T) - u) % Q
            st[j]["p"][h] = seeds, tag
            path = [puncture(r, int(d)) for r, d in zip(roots, dig)]
            got = [grow(p, int(d)) for p, d in zip(path, dig)]
            st[h]["path"][j], st[h]["v"][j] = path, (got, dig, keys_on(got, dig, diff, ROWS, "set-up", name, j, h))
            sent = [checked(x) for x in seeds]
            recs[h] = lie(j, h, dict(su=name, j=j, h=h, pad=H("pad hash", name, j, h, st[j]["pk"][h]), trees=sent, diffs=[H(diff[:, c]) for c in range(COLS)])), sent, diff
        top = {h: H(x[0]) for h, x in recs.items()}
        sig = net.sign(st[j]["sk"], "records", KEY, name, j, top)
        for h, (rec, sent, diff) in recs.items():
            if Named(net, h, st[h], h in net.bad).store(j=j, rec=rec, top=top, sig=sig, trees=rec["trees"] if j in net.bad and not getattr(net, "true_trees", False) else sent, diff=diff) is None:
                return None
    return st, sk, link


def record_signed(net, vk, su, j, rec, top, sig): return H(rec) in top.values() and net.valid(vk[j], sig, "records", KEY, su, j, top)
def record_placed(h, rec, top, sig): return top.get(h) == H(rec)
def record_names(j, h, rec, top, sig): return (rec["j"], rec["h"]) == (j, h)
def record_holds(net, vk, su, j, h, *x): return record_signed(net, vk, su, j, *x) and record_placed(h, *x) and record_names(j, h, *x) and x[0]["su"] == su


class Named(Signer):
    luck, gone = {}, False  # a factor on a width stands for a rare long draw

    def keeps(s, rule):
        s.net.met.update({rule} - BASE)
        return not s.corrupt and rule not in s.net.drop

    def forms(s, rule): return s.keeps(rule) or s.corrupt and rule not in s.net.drop  # a rule on how all parties form a value
    def uses(s, rule): return True
    def zs(s, count, m, *label, over=None): return sum(sign(s.i, j) * stream(s.st["pk"][j], count, m, *label) for j in s.S if j != s.i) % m
    def signed(s, kind, *m): return s.net.sign(s.st["sk"], kind, KEY, s.st["name"], s.sid, s.i, *m)
    def link(s, name, fields, **more): s.links.append(dict(step=name, dg=s.dg, totals=list(s.totals), fields=fields, **more))
    def handed(s, out): return {("to", h): x[0] for h, x in out.items()}

    @step("j", "rec", "top", "sig", "trees", "diff")
    def store(s, j, rec, top, sig, trees, diff):
        got, su = s.st["v"][j][0], s.st["name"][1]
        own = dict(su=su, j=j, h=s.i, pad=H("pad hash", su, j, s.i, s.st["pk"][j]), trees=[checked(x, t[1]) for x, t in zip(got, trees)], diffs=[H(diff[:, c]) for c in range(COLS)])
        s.need(trees=own["trees"] == trees, record_fields=H(rec) == H(own), record_signed=record_signed(s.net, s.st["vk"], su, j, rec, top, sig) and top.get(s.i) == H(rec))
        s.st["rec"][j] = rec, top, sig
        return True

    def tags(s, tags, rule, *m):
        """A signed head may stand for the tag on an opening."""
        tags = dict(tags)
        for j, case in s.heads.items():
            last, body = case["links"][-1], m[-1][j]
            mine = [H(v) for k, v in last["fields"].items() if k == ("to", s.i) or k[0] == "to" and not s.keeps("stand in at the own place")]
            s.need(stand_in_signed=s.net.valid(s.st["vk"][j], case["sig"], "head", KEY, s.st["name"], s.sid, j, s.task, head(s.net, case["links"])),
                   stand_in_on_the_own_view=H((last["step"], last["dg"], last["totals"])) == H((s.now, s.dg, s.totals)),
                   stand_in_on_the_call=H(last.get("call")) == H(m[1] if s.now == "check" else None), stand_in_on_the_bytes=H(body) in mine)
            tags[j] = s.tag(j, j, s.i, *m[:-1], body)
        s.heads = {}
        s.said = dict(tags=[j for j in s.o if tags.get(j) != s.tag(j, j, s.i, *[x[j] if isinstance(x, dict) else x for x in m])])
        super().tags(tags, rule, *m)
        s.said = None

    def total(s, e, rnd, tags):
        s.totals.append(super().total(e, rnd, tags))
        return s.totals[-1]

    @step("S", "form")
    def start(s, S, form):
        out = Signer.start.__wrapped__(s, S, form)
        s.opened = OPENED
        return out

    def due(s, at):
        """The test of order, ahead of a step of the base that makes it again."""
        s.turn(at)
        s.at = at

    @step("nonces")
    def upload(s, nonces):
        """A party holds one session at a time. The kept values of the last one go here."""
        s.turn(0)
        s.need(own_nonce=nonces.get(s.i) == s.nonce)
        s.at = 0
        s.links, s.totals, s.answered, s.sent, s.heads, s.q, s.said, s.gone = [], [], set(), {}, {}, {}, None, False
        s.chi5 = s.chi11 = s.pf = s.ow = s.M = s.skip = s.t = s.di = s.lnw = s.dg6 = s.dg7 = s.dg8 = s.dg9 = None
        s.task = s.S, s.form, s.opened, nonces
        out = Signer.upload.__wrapped__(s, nonces)
        s.link("upload", {("ct",): out["ct"], ("cm",): out["cm"], **s.handed(out["hand"])})
        return out

    def opening(s, e, at):
        s.link("toss%d" % (e + 1), {("open",): s.rnd[e]})
        return super().opening(e, at)

    def need(s, **tests):
        """A failed test in turn(), or after it in the same step, ends the session. The party keeps what heads, disputes and the review read."""
        try:
            super().need(**tests)
        except Refused:
            s.gone = s.at is None and not s.keeps("kept after a failure")
            raise

    def members(s): return s.task[0] if s.forms("members from the task") else s.S
    def partners(s): return [j for j in s.members() if j != s.i]

    def holds(s):
        if s.gone or s.st["marks"] & set(s.members()) and not s.corrupt and not s.keeps("beside a mark"):
            raise Refused("erased")

    @step("S")
    def instead(s, S):
        """What a party sends in place of a message that it refused: a complaint on each marked member, or its report."""
        return dict(complaints=[s.complain(j=j) for j in sorted(s.disk & set(S))], report=getattr(s, "said", None))

    def gauss(s, w, n): return super().gauss(w * s.luck.get(w, 1), n)

    @step("rnd", "tags")
    def project(s, rnd, tags):
        z = Signer.project.__wrapped__(s, rnd, tags)
        s.at = None
        s.need(own_bound=sum(z**2) <= BETA1)
        s.at = 3
        s.link("project", {("z",): z})
        return z

    @step("z")
    def toss2(s, z):
        s.turn(3)
        s.zsum = z
        s.view(z)
        return s.opening(1, 4)

    @step("rnd", "tags")
    def early(s, rnd, tags):
        out = Signer.early.__wrapped__(s, rnd, tags)
        s.link("early", s.handed(out))
        s.sent["early"], s.chi5 = (s.dg, list(s.totals)), s.chi
        return out

    def tested(s, j): return H(s.dg, s.totals, s.ck[:2] if s.now == "check" else None, s.took[j], s.got[j][0])

    @step("ct", "cm", "hand")
    def toss1(s, ct, cm, hand):
        s.due(1)
        s.took = {j: x[0] for j, x in hand.items()}
        return Signer.toss1.__wrapped__(s, ct, cm, hand)

    def columns(s, j, *a):
        before, s.failed = s.failed, False
        out = super().columns(j, *a)
        if s.failed:
            s.st["why"][j] = s.sid, s.now, s.tested(j), s.ck[0] if s.now == "check" else None
        s.failed |= before
        return out

    @step("hand", "heads?")
    def multiply(s, hand, heads=None):
        s.turn(5)
        s.now, s.heads, s.got = "early", heads or {}, hand
        s.said = dict(sum=s.verify(0, hand, s.chi.dot(s.zsum - s.z - s.G.dot(s.sum - s.ct + s.pad))), rest=sum((s.zsum - s.z) ** 2) <= B3)
        s.need(K4=s.said["sum"], K3_on_B3=s.said["rest"])
        s.said = None
        hw = res(NS, P, s.fresh())
        hw[s.opened] = 0
        s.ow, s.hw, s.dg6 = times(s.ph, s.ph), hw, s.dg
        s.M = near(s.gauss(SPM, NS), s.ow + np.concatenate([unslot(x) for x in cut(hw)])) - s.ow
        s.pf = (ds(s.a, s.sum, s.f) + s.M + times(s.sum, s.sum) * (s.i == s.S[0]) + s.zs(NS, Q, "product", s.dg)) % Q
        s.at = 6
        out = dict(top=rounded(s.pf), hash=H("pf", s.sid, s.i, s.pf) if s.form == "main" else None)
        s.link("multiply", {("top",): out["top"], ("hash",): out["hash"]})
        return out

    @step("squares", "hidden", "hashes")
    def program1(s, squares, hidden, hashes):
        if s.keeps("order before writes"):
            s.due(6)
        if s.form == "main":
            s.at, at = None, s.at
            s.need(a_hash_for_each_member=set(hashes) == set(s.S), own_hash=hashes.get(s.i) == H("pf", s.sid, s.i, s.pf))
            s.at = at
        s.view(hashes)
        s.skip = s.form == "main" and not rooted(squares) and s.forms("after C7")
        if s.skip:
            s.turn(6)
            s.view(squares)
            s.squares, s.inv, s.at = squares, inverses(squares), 7
        out = "skip" if s.skip else Signer.program1.__wrapped__(s, squares, hidden)
        s.dg7 = s.dg
        s.link("program1", {("t",): out, ("took",): hidden})
        return out

    @step("t")
    def program2(s, t):
        if s.skip:
            s.turn(7)
            s.view(t)
            s.t, s.at = t, 8
        elif t not in range(P):
            s.at = None
            raise Refused("fields")
        out = "skip" if s.skip else Signer.program2.__wrapped__(s, t)
        s.dg8 = s.dg
        s.link("program2", {("t",): out})
        return out

    @step("t")
    def toss3(s, t):
        if not s.skip and t not in range(P):
            s.at = None
            raise Refused("fields")
        return Signer.toss3.__wrapped__(s, t)

    def unread(s): return s.skip if s.forms("lanes from the squares") else s.t == "skip"  # the miss of C7, as lanes and the review read it

    @step("rnd", "tags")
    def lanes(s, rnd, tags):
        s.turn(9)
        s.di, s.lnw, s.tot = weigh(s.total(2, rnd, tags), s.inv, s.squares, s.t, s.t2, s.unread())
        s.dg9 = s.dg
        s.need(K6=all(-HL + ML <= v + const(d, s.ow) < HL - ML for v, d in zip(s.iv, s.di)))
        s.A = lane_matrix(s.a, s.sum, s.di, s.lnw)
        s.c, s.at = (s.A.dot(s.f) + s.lm) % Q, 10
        out = (s.c + s.zs(6, Q, "lanes", s.dg)) % Q
        s.link("lanes", {("c",): out})
        return out

    @step("cl")
    def toss4(s, cl):
        s.turn(10)
        s.cl = cl
        s.view(cl)
        return s.opening(3, 11)

    @step("rnd", "tags")
    def final(s, rnd, tags):
        out = Signer.final.__wrapped__(s, rnd, tags)
        s.link("final", s.handed(out))
        s.sent["final"], s.chi11 = (s.dg, list(s.totals)), s.chi
        return out

    @step("hand")
    def done(s, hand):
        s.turn(12)
        s.now, s.got = "final", hand
        ok, ls = s.verify(1, hand, s.chi.dot(s.cl - s.c)), cen(s.cl + lane_public(s.sum, s.di, s.lnw), Q)
        bound, cls = all(abs(ls) <= (len(s.S) + 1) * H1), all((ls[0::2] + RADIX * ls[1::2] - s.tot) % P == 0)
        s.said = dict(sum=ok, rest=bound and cls and not s.skip)
        s.need(K8=ok, K7_bound=bound, K7_class=cls, never_ready=not s.skip)
        s.said = None
        s.at = "passed"
        return True

    @step("group", "claims")
    def check(s, group, claims):
        out = Signer.check.__wrapped__(s, group, claims)
        s.link("check", s.handed(out), call=(group, claims))
        return out

    @step("group", "hand", "heads?")
    def accept(s, group, hand, heads=None):
        """As in the base, but the last value of each R is formed from omega, so a moved omega fails a column test. A miss of K9 is reported."""
        if group not in s.open_calls:
            raise Refused("fields")
        s.turn("ready")
        s.now, s.heads, s.got, s.said, s.ck = "check", heads or {}, hand, None, s.open_calls.pop(group)
        group, claims, (Wl, Wf, Phi, t) = s.ck
        s.tags({j: x[1] for j, x in hand.items()}, "tag_on_opening", s.dg, (group, claims), {j: x[0] for j, x in hand.items()})
        s.failed, sums = False, True
        for j in s.o:
            om, diff, R = hand[j][0]
            xi, key = second(s, j, s.i, om, diff), s.keys(j, [[], diff], s.covers(group))
            for e in range(2):
                x = last(R[e][0], xi[e].dot(om)) if s.keeps("last value from omega") else R[e][0]
                sums &= (s.columns(j, weight(s.S, j) * xi[e].dot(Wl) % Q, xi[e].dot(Wf) % Q, key[e], x, R[e][1], s.dg) - xi[e].dot(om)) % Q == 0
        s.need(column_test=not s.failed, sum_of_R=sums)
        own = Wf[:, M:].dot(np.concatenate([s.toward(s.i, 6, "zeta"), s.toward(s.i, 6, "zeta'")]))
        W = cen(sum(hand[j][0][0] for j in s.o) + own + Phi.dot(s.sum - s.ct + s.pad), Q)
        s.said = dict(K9=False)
        s.need(K9_bound=all(abs(W) <= len(s.o) * BW), K9_class=all((W + Phi.dot(s.ph) - t) % P == 0))
        s.said, s.at = None, "ready"
        return True

    @step("group?")
    def seal(s, group=None):
        """The chain of the session, and for a call its own link after it."""
        s.holds()
        s.net.met.add("chains by call")
        links = s.links if "chains by call" in s.net.drop else [x for x in s.links if x["step"] != "check" or x["call"][0] == group]
        return s.signed("head", s.task, head(s.net, links))

    @step("j")
    def complain(s, j):
        s.need(marked=j in s.disk)
        seeds, dig, key = s.st["v"][j]
        u, t = leaves(seeds, ROWS, "set-up", s.st["name"][1], j, s.i)
        diff = {c: ((key[:, c] + t[:, c]) * pow(int(dig[c]), -1, Q) - u[:, c]) % Q for c in range(COLS) if dig[c]}
        body = dict(h=s.i, j=j, why=s.st["why"].get(j), record=s.st["rec"][j], dig=dig, path=s.st["path"][j], diff=diff)
        return body, s.net.sign(s.st["sk"], "complaint", KEY, s.st["name"], body)

    def values(s, kind, chi=None):
        """The own q for each partner. The weights come from memory, which holds them once the step of the test is sent."""
        if kind[0] == "review":
            w = lane_draws(s.totals[2], s.unread())
            return {i: review_parts(s.st["pk"][i], s.sid, (s.dg6, s.dg7, s.dg8, s.dg9), s.di, s.lnw, w, s.forms("joined q")) for i in s.partners()}
        if chi is None or s.keeps("formed weights"):
            if kind[0] not in s.sent:
                raise Refused("fields")
            chi = s.chi5 if kind[0] == "early" else s.chi11
        join = (lambda x: sum(x) % Q) if s.forms("joined q") else lambda x: x
        return {i: {h: join(q_parts(s.st["pk"][i], s.sid, kind[0], h, chi, s.G, s.dg9)) for h in kind[1]} for i in s.partners()}

    @step("test", "hs", "chi?")
    def answer(s, test, hs, chi=None):
        """The answer in a dispute, for all listed verifiers at once."""
        s.holds()
        s.need(sent=test in s.sent, member=set(hs) <= set(s.members()), once=test not in s.answered)
        s.q[test, hs] = s.values((test, hs), chi)
        s.answered.add(test)
        s.at = None if s.keeps("no later step") else s.at
        return s.say((test, hs))

    def say(s, kind):
        view = s.sent.get(step_of(kind))
        return dict(q=s.q[kind], view=view, sig=s.signed("q", kind, view, s.q[kind]))

    @step()
    def review(s):
        s.holds()
        s.need(sent="final" in s.sent, once="review" not in s.answered)
        if s.dg9 is None:
            raise Refused("fields")  # it holds no weights of lanes in this session
        s.answered.add("review")
        ls = O(s.lm[c] - const(d, s.M) + (c % 2 == 0) * const(s.lnw[c // 2], s.ph) for c, d in enumerate(s.di))
        s.need(own_lanes=all(abs(ls) <= H1))
        s.q["review", 0] = s.values(("review", 0))
        s.at = None
        return dict(s.say(("review", 0)), pf=s.pf)

    @step("kind", "of", "i", "q", "view", "sig")
    def unlock(s, kind, of, i, q, view, sig):
        """The opening of a pad key. It is shown the answer of partner i, which was signed for the dispute named in of."""
        s.holds()
        s.need(answered=kind in s.q, partner=i in s.partners())
        own = s.q[kind] if kind in s.q else s.values(kind)  # with no own answer, the values that it would have sent
        s.need(q_signed=s.net.valid(s.st["vk"][i], sig, "q", KEY, s.st["name"], s.sid, i, of, view, q),
               q_on_the_own_view=of == kind and H(view) == H(s.sent.get(step_of(kind))), q_differs=H(q.get(s.i)) != H(own.get(i)))
        return dict(key=s.st["pk"][i], record=s.st["rec"][i])


def step_of(kind): return "early" if kind[0] == "early" else "final"


def q_parts(key, sid, test, h, chi, G, dg9):
    pc = stream(key, 1, Q, sid, h, ("cover", int(test == "final")))[0]
    return [pc, chi.dot(G.dot(stream(key, NS, Q, "upload", sid))) % Q if test == "early" else -chi.dot(stream(key, 6, Q, "lanes", dg9)) % Q]


def rooted(squares): return all(any(r * r % P == v for r in range(1, P // 2 + 1)) for v in squares[:2])
def inverses(squares): return [pow(2 * next((r for r in range(1, P // 2 + 1) if r * r % P == v), 1), -1, P) for v in squares[:2]]  # as in the base, with 1 for a missing root
def lane_draws(seed, skip=False): return [res(len(OPENED) + 2, P, seed, l) * O([not skip] * 2 + [1] * len(OPENED)) for l in range(LANES)]


def weigh(seed, inv, squares, t, t2, skip):
    """The lanes of the base. After a failure of C7 they weigh the opened squares only, and t and t2 stay unread."""
    if not skip:
        return lane_weights(seed, inv, squares, OPENED, t, t2)
    di, tot = [], []
    for w in lane_draws(seed, True):
        ws = O([0] * NS)
        ws[OPENED] = w[2:]
        q = np.concatenate([np.append(x[0], -x[:0:-1]) for x in cut(lin(ws))])
        di += [cen(q, RADIX), (q - cen(q, RADIX)) // RADIX]
        tot.append(w[2:].dot(O(squares)) % P)
    return di, [O([0] * NS)] * LANES, O(tot)


def review_parts(key, sid, dgs, di, lnw, w, joined=True):
    pl, pp, ps = stream(key, 6, Q, "lanes", dgs[3]), stream(key, NS, Q, "product", dgs[0]), stream(key, NS, Q, "upload", sid)
    parts = [pl, O(-const(d, pp) % Q for d in di), O((c % 2 == 0) * const(lnw[c // 2], ps) % Q for c in range(6))]
    po = [stream(key, 1, P, "prep", rd, dg)[0] for rd, dg in ((7, dgs[1]), (8, dgs[2]))]
    return [sum(parts) % Q if joined else parts, O((x[0] * po[0] + x[1] * po[1]) % P for x in w)]


class Chain:
    """The digests and totals that task and common replies give."""

    def __init__(c, name, task, replies):
        c.sid = dg = H("sid", KEY, name, *task)
        c.at, c.r, totals = {"upload": (dg, [])}, replies, []
        for key, links, e in (("up", ("toss1",), None), ("rnd0", ("project",), 0), ("z", ("toss2",), None), ("rnd1", ("early", "multiply"), 1), ("hashes", (), None), ("squares", ("program1",), None),
                              ("t", ("program2",), None), ("t2", ("check", "toss3"), None), ("rnd2", ("lanes",), 2), ("cl", ("toss4",), None), ("rnd3", ("final",), 3)):
            if key not in replies:
                break
            dg = H("view", dg, replies[key] if key == "up" else (replies[key],))
            totals = totals + ([] if e is None else [toss(c.sid, e, replies[key])])
            c.at.update({x: (dg, totals) for x in links})

    def lanes(c, name, task, formed=True):
        """formed reads the miss of C7 from the squares, and else it is read from the relayed t."""
        r, a = c.r, vec(name, c.sid)
        ct = (r["up"][0] << CUT) + len(task[0]) * 2 ** (CUT - 1)
        inv = inverses(r["squares"])
        c.skip = not rooted(r["squares"]) if formed else r["t"] == "skip"
        di, lnw, c.tot = weigh(c.at["lanes"][1][2], inv, r["squares"], r["t"], r["t2"], c.skip)
        return a, ct, di, lnw, inv


def whole(S, j, kind, x):
    """An answer holds values for each partner: in a dispute one for each listed verifier, and in the review one for each claim and lane, beside pf."""
    q = [x["q"].get(i) for i in S if i != j]
    if kind[0] != "review":
        return all(v is not None and all(isinstance(v.get(h), (int, list)) for h in kind[1]) for v in q)
    return "pf" in x and all(v is not None and len(v) == 2 and np.shape(v[0])[-1:] == (6,) and np.shape(v[1]) == (LANES,) for v in q)


RING = {("multiply", "top"): 2**BT, ("program1", "t"): P, ("program2", "t"): P, ("lanes", "c"): Q}  # ct and z are summed over the integers


class Judge(Party):
    """It reads messages only. The name of the store is a field of the task. As the coordinator it gets links with no signature, from its own log. A step gives the set of names, or None if it refuses the case."""

    def __init__(s, net, name, vk, outsider):
        super().__init__(net, "judge")
        s.store, s.vk, s.out = name, vk, outsider

    def keeps(s, rule):
        s.net.met.update({rule} - BASE)
        return rule not in s.net.drop

    def fails(s, rule, ok): return s.keeps(rule) and not ok
    def valid(s, i, sig, kind, sid, *m): return s.net.valid(s.vk[i], sig, kind, KEY, s.store, sid, i, *m)

    def su(s, rec): return s.store[1] if s.keeps("set-up from the task") else rec["su"]

    def links(s, task, j, case):
        sid = H("sid", KEY, s.store, *task)
        s.need(head_signed=not s.out or s.valid(j, case["sig"], "head", sid, task, head(s.net, case["links"])))
        return sid, {x["step"]: x for x in case["links"]}

    def replay(s, task, replies, link):
        c = Chain(s.store, task, replies)
        s.need(replies=c.at[link["step"]][0] == link["dg"])
        return c

    @step("body", "sig", "task", "case", "replies?")
    def complaint(s, body, sig, task, case, replies=None):
        h, j, dig, (rec, top, rsig) = body["h"], body["j"], body["dig"], body["record"]
        s.need(complaint_signed=s.net.valid(s.vk[h], sig, "complaint", KEY, s.store, body))
        sid, L = s.links(task, j, case)
        link = body["why"] and next((x for x in case["links"] if (x["step"], x.get("call", [None])[0]) == (body["why"][1], body["why"][3])), None)  # the name of a step holds its group
        if not link:
            raise Refused("fields")
        case = link["step"] in ("early", "final", "check") and h != j and {h, j} <= set(task[0])
        s.need(case=case)
        s.need(tested_bytes=body["why"][0] == sid and body["why"][2] == H(link["dg"], link["totals"], link.get("call"), L["upload"]["fields"].get(("to", h)), link["fields"].get(("to", h))))
        s.need(depth=len(dig) == len(body["path"]) == COLS and all(len(p) == B and 0 <= d < 2**B for p, d in zip(body["path"], dig)))
        seeds = [grow(p, int(d)) for p, d in zip(body["path"], dig)]
        cols, su = [c for c in range(COLS) if dig[c]], s.su(rec)
        if (s.fails("record at the judge", record_holds(s.net, s.vk, su, j, h, rec, top, rsig)) or s.fails("leaves", [checked(x, t[1]) for x, t in zip(seeds, rec["trees"])] == rec["trees"])
                or s.fails("differences", all(H(body["diff"].get(c)) == rec["diffs"][c] for c in cols))):
            return {h}
        if not case:
            return {j}  # no message of j passes a test that the task does not hold
        diff = np.array([body["diff"][c] if dig[c] else O([0] * ROWS) for c in range(COLS)], object).T
        me = Named(s.net, h, dict(key=KEY, name=s.store, marks=set(), why={}, v={j: (seeds, dig, keys_on(seeds, dig, diff, ROWS, "set-up", su, j, h))}), True)
        lam = weight(task[0], j)
        me.sid, me.now, me.failed, me.tested = sid, None, False, lambda j: None
        me.key, msg, a = {j: me.keys(j, L["upload"]["fields"]["to", h], "rows")}, link["fields"]["to", h], vec(s.store, sid)
        if link["step"] == "check":
            me.dg, (group, claims) = link["dg"], link["call"]
            me.ck = group, claims, check_weights(a, me.dg, group, claims)
            xi, key = second(me, j, h, msg[0], msg[1]), me.keys(j, [[], msg[1]], ("check", group))
            for e in range(2):
                me.columns(j, lam * xi[e].dot(me.ck[2][0]) % Q, xi[e].dot(me.ck[2][1]) % Q, key[e], last(msg[2][e][0], xi[e].dot(msg[0])), msg[2][e][1], me.dg)
            return {j} if me.failed else {h}
        if link["step"] == "early":
            wl, wf = early_weights(a, gmat(link["totals"][0]), res(M, Q, link["totals"][1]), task[1])
        else:
            a, ct, di, lnw, _ = s.replay(task, replies, link).lanes(s.store, task, s.keeps("lanes from the squares"))
            chi = res(6, Q, link["totals"][3])
            wl, wf = chi.dot(lane_matrix(a, ct, di, lnw)) % Q, np.concatenate([O([0] * M), chi, O([0, 0])])
        me.columns(j, lam * wl % Q, wf, me.key[j][(link["step"] == "final") - 2], *msg, link["dg"])
        return {j} if me.failed else {h}

    @step("body", "sig", "sender", "members", "answer")
    def instead(s, body, sig, sender, members, answer):
        """At the coordinator: a complaint on a session of which it holds no copies, in place of a message. answer says that the message is one of a dispute or a review."""
        h, j = body["h"], body["j"]
        ok = h == sender and j != h and j in members and s.net.valid(s.vk[h], sig, "complaint", KEY, s.store, body)
        return {("apart", (h, j))} if ok and not s.fails("no complaint for an answer", not answer) and (answer or s.keeps("older mark")) else {("silent", sender)}

    @step("task", "j", "case")
    def long(s, task, j, case): return {j} if s.fails("bound at the judge", sum(s.links(task, j, case)[1]["project"]["fields"]["z",] ** 2) <= BETA1) else set()

    @step("task", "j", "case", "e")
    def opening(s, task, j, case, e):
        sid, L = s.links(task, j, case)
        return {j} if s.fails("public tests", L["upload"]["fields"]["cm",][e] == H("cm", sid, j, e, L["toss%d" % (e + 1)]["fields"]["open",])) else set()

    @step("task", "j", "case", "replies")
    def shape(s, task, j, case, replies):
        """Counts and ranges of the last message of j."""
        x = list(s.links(task, j, case)[1].values())[-1]
        skip = x["step"] in ("program1", "program2") and task[1] == "main" and not rooted(s.replay(task, replies, x).r["squares"])
        f, to = x["fields"], [x["fields"].get(("to", h)) for h in task[0] if h != j]
        fits = lambda v, count, m: isinstance(v, np.ndarray) and v.shape == (count,) and all(0 <= y < m for y in v)
        opens = lambda v: len(v) == 2 and fits(v[0], 2 * K - 1, Q)
        rows = (M + (8 if task[1] == "main" else 12)) // K
        ok = dict(upload=lambda: fits(f["ct",], NS, (Q >> CUT) + 1) and len(f["cm",]) == 4 and all(v[0].shape == (rows, COLS) and [len(y) for y in v[1]] == [D + 1] * 2 for v in to),
                  project=lambda: f["z",].shape == (M,), early=lambda: all(map(opens, to)), final=lambda: all(map(opens, to)), lanes=lambda: fits(f["c",], 6, Q),
                  multiply=lambda: fits(f["top",], NS, 2**BT) and isinstance(f["hash",], bytes) == (task[1] == "main"), program1=lambda: f["t",] == "skip" if skip else f["t",] in range(P),
                  check=lambda: all(fits(v[0], LANES, Q) and [len(y) for y in v[1]] == [D + 1] * 2 and len(v[2]) == 2 and all(map(opens, v[2])) for v in to))
        ok["program2"] = ok["program1"]
        handed = x["step"] not in ("upload", "early", "final", "check") or len([k for k in f if k[0] == "to"]) == len(to) and all(v is not None for v in to)
        return {j} if s.fails("counts and ranges", handed and ok.get(x["step"], lambda: True)()) else set()

    def answers(s, task, kind, cases, answers, step_):
        sid, L, view = None, {}, None
        for j in task[0]:
            sid, L[j] = s.links(task, j, cases[j])
            view = view or (L[j][step_]["dg"], L[j][step_]["totals"])
            s.need(one_view=H(view) == H((L[j][step_]["dg"], L[j][step_]["totals"])), answer_signed=s.valid(j, answers[j]["sig"], "q", sid, kind, view, answers[j]["q"]))
            if not whole(task[0], j, kind, answers[j]):
                raise Refused("fields")
        return sid, L, view

    def over(s, task, j, q): return {i: v for i, v in q.items() if i in task[0] and i != j or not s.keeps("partners from the task")}.items()

    def pairs(s, task, answers, opened, form):
        """Keys that open where the two ends of a pair differ. opened maps a pair (end that opens, other end) to key and record."""
        out = set()
        for i in task[0]:
            for j in task[0]:
                if i < j and s.fails("pairs agree", H(answers[i]["q"].get(j)) == H(answers[j]["q"].get(i))):
                    good = [(a, b, x["key"]) for (a, b), x in opened.items() if {a, b} == {i, j} and not s.fails("key on the record", x["record"][0]["pad"] == H("pad hash", *[x["record"][0][k] for k in ("su", "j", "h")], x["key"]))
                            and not s.fails("other end", record_signed(s.net, s.vk, s.su(x["record"][0]), b, *x["record"])) and not s.fails("place of the record", record_placed(a, *x["record"]))
                            and not s.fails("names in the record", record_names(b, a, *x["record"]))]
                    off = lambda a, b, key: H(answers[a]["q"].get(b)) != H(form(key, a))
                    for a, b, key in good:  # a key names the signer of its record only
                        out |= {b} if off(b, a, key) else {("silent", a)} if not s.out and s.keeps("opener silent") else set()
                        out |= {a} if not s.keeps("signer of the record") and off(a, b, key) else set()
                    out |= {("silent", i), ("silent", j)} if not good and not s.out and s.keeps("both ends silent") else set()
        return out

    @step("task", "test", "hs", "cases", "answers", "opened")
    def dispute(s, task, test, hs, cases, answers, opened):
        sid, L, (dg, totals) = s.answers(task, (test, hs), cases, answers, test)
        flat = lambda x: sum(x) % Q if isinstance(x, list) else x
        G, chi, out = gmat(totals[0]), res(M, Q, totals[1]) if test == "early" else res(6, Q, totals[3]), set()
        for h, j in ((h, j) for h in hs for j in task[0] if j != h):
            f = {k: x["fields"] for k, x in L[j].items()}
            own = f["project"]["z",] - G.dot((f["upload"]["ct",] << CUT) + 2 ** (CUT - 1)) if test == "early" else f["lanes"]["c",]
            rho = SUM.dot(f[test]["to", h][0]) if ("to", h) in f[test] else 0  # an empty leaf
            if s.fails("each sender", (rho - chi.dot(own) - sum(sign(j, i) * flat(v[h]) for i, v in s.over(task, j, answers[j]["q"]))) % Q == 0):
                out.add(j)
        join = (lambda x: x) if "joined q" in s.net.drop else flat
        dg9 = lambda a, h: L.get(a if s.keeps("labels from the accused") else h, {}).get("lanes", {}).get("dg")
        return out | s.pairs(task, answers, opened, lambda key, a: {h: join(q_parts(key, sid, test, h, chi, G, dg9(a, h))) for h in hs})

    @step("task", "cases", "answers", "opened", "replies", "hidden")
    def review(s, task, cases, answers, opened, replies, hidden):
        sid, L, (dg, totals) = s.answers(task, ("review", 0), cases, answers, "final")
        c = s.replay(task, replies, L[task[0][0]]["final"])
        a, ct, di, lnw, inv = c.lanes(s.store, task, s.keeps("lanes from the squares"))
        w, out = lane_draws(totals[2], c.skip), set()
        number = lambda x: 0 if c.skip or x == "skip" else x
        fs, flat = formulas(inv, number(replies["t"])), lambda x: sum(x) % Q if isinstance(x, list) else x
        for j in task[0]:
            f, pf, q, first = {k: x["fields"] for k, x in L[j].items()}, answers[j]["pf"], dict(s.over(task, j, answers[j]["q"])), j == task[0][0]
            hashed = (replies["hashes"].get(j) if s.keeps("listed hash") else f["multiply"]["hash",]) == H("pf", sid, j, pf)
            s.need(product_at_an_outsider=hashed or not s.out)  # no signature holds pf, so only its hash ties it to j
            if s.fails("hash of the product", hashed) or np.shape(pf) != (NS,) or s.fails("rounding", all(rounded(pf) == f["multiply"]["top",])):
                out.add(j)
                continue
            own = (f["upload"]["ct",] << CUT) + 2 ** (CUT - 1)
            ls = cen(f["lanes"]["c",] - O(const(d, (pf - first * times(ct, ct)) % Q) - (e % 2 == 0) * const(lnw[e // 2], own) for e, d in enumerate(di)) - sum(sign(j, i) * flat(v[0]) for i, v in q.items()), Q)
            back = O(sum((x[0] * fs[0][1][p] + x[1] * fs[1][1][p]) * v for p, v in (f["program1"]["took",] if s.keeps("hidden in the head") else hidden[j]).items()) + first * (x[0] * fs[0][2] + x[1] * fs[1][2]) for x in w)
            V = O(x[0] * number(f["program1"]["t",]) + x[1] * number(f["program2"]["t",]) for x in w) - sum(sign(j, i) * v[1] for i, v in q.items()) - back
            if s.fails("lane bound", all(abs(ls) <= H1)) or s.fails("lane class", all((ls[0::2] + RADIX * ls[1::2] - V) % P == 0)):
                out.add(j)
        dgs = [c.at[x][0] for x in ("multiply", "program1", "program2", "lanes")]
        return out | s.pairs(task, answers, opened, lambda key, a: review_parts(key, sid, dgs, di, lnw, w, "joined q" not in s.net.drop))

    @step("task", "cases", "field", "value", "marks", "sig")
    def sums(s, task, cases, field, value, marks, sig):
        got = [s.links(task, j, cases[j]) for j in task[0]]
        parts = [x[1][field[0]]["fields"][field[1],] for x in got]
        s.need(sum_signed=s.valid(N, sig, "sum", got[0][0], field, value, marks), parts_under_the_sum=marks == [H(x) for x in parts])
        return {"coordinator"} if s.fails("sums", np.all((sum(parts) % RING[field] if field in RING else sum(parts)) == value)) else set()


class Pair(Judge):
    """One pair on samples: 8 columns of two trees of depth 2, a listed share of 16 values and one linear claim. The object plays the role that its steps name."""

    low = [-2, 0] * smp.C  # the number of leaf 0 in each tree

    def __init__(s, net, role, corrupt=False):
        Party.__init__(s, net, role, corrupt)
        s.mark = False

    def keeps(s, rule): return Named.keeps(s, rule)
    def rows(s, seeds): return [[smp.draws(H(z, t, x), smp.SR, 16) if z else O([0] * 16) for x, z in enumerate(col)] for t, col in enumerate(seeds)]
    def part(s, rows, num): return [sum((d - x - o) * r for x, r in enumerate(col)) for col, d, o in zip(rows, num, s.low)]
    def record(s, trees, diffs, top, ctr): return dict(trees=trees, diffs=[H(x) for x in diffs], top=H(top), ctr=H(ctr))
    def long_keys(s, rows, num, diffs): return (lambda k: [4 * k[2 * c] + k[2 * c + 1] for c in range(smp.C)])([p + d * x for p, d, x in zip(s.part(rows, num), num, diffs)])
    def sums(s, num, lk, top, ctr, gamma, rho): return (smp.GQ.dot(smp.keys_of((O(4 * num[0::2] + num[1::2]), lk), Q, "share", 0, top, ctr)).dot(gamma) - smp.GQ.dot(4 * num[0::2] + num[1::2]) * rho) % Q

    @step()
    def commit(s):
        s.sk, s.vk = s.net.pair("sig")
        s.os, s.w, roots = O(np.rint(s.net.rng.normal(0, smp.SS, 16))), res(16, Q, s.fresh()), [s.fresh(16) for _ in s.low]
        rows = s.rows([tree(r, 2) for r in roots])
        diffs, tags = [s.os - sum(col) for col in rows], [-x for x in s.part(rows, [0] * len(rows))]
        x, ctr, s.tg = smp.sample(s.net, s.os, Q, s.w, "share"), [], []
        for c in range(smp.C):
            nb = smp.apply(x["a"], 4 * tags[2 * c] + tags[2 * c + 1], 0, 16) + O(np.rint(s.net.rng.normal(0, smp.SP, 16)))
            ctr.append(smp.count(nb, smp.WIN + 8 * abs(x["res"]), smp.Q2 // Q))
            s.tg.append((nb + smp.spread(ctr[-1], 16, Q)) % smp.Q2 // (smp.Q2 // Q))
        s.net.roots = roots  # for the ideal transfers
        trees = [checked(tree(r, 2)) for r in roots]
        rec = s.record(trees, diffs, x["top"], ctr)
        return dict(vk=s.vk, trees=trees, diffs=diffs, top=x["top"], ctr=ctr, rec=rec, sig=s.net.sign(s.sk, "record", rec))

    @step("vk", "trees", "diffs", "top", "ctr", "rec", "sig")
    def keep(s, vk, trees, diffs, top, ctr, rec, sig):
        at = s.net.rng.integers(0, 4, len(trees))
        s.path, s.num = [puncture(r, int(d), 2) for r, d in zip(s.net.roots, at)], O(at) + O(s.low)
        seeds = [grow(p, int(d)) for p, d in zip(s.path, at)]
        own = s.record([checked(x, t[1]) for x, t in zip(seeds, trees)], diffs, top, ctr)
        s.need(record_fields=H(own) == H(rec), record_signed=s.net.valid(vk, sig, "record", rec))
        s.lk, s.shallow, s.ctr, s.top, s.rec = s.long_keys(s.rows(seeds), s.num, diffs), diffs[1::2], ctr, top, (rec, sig)
        s.sk, s.vk = s.net.pair("sig")
        return s.vk

    @step("gamma")
    def claim(s, gamma):
        x = gamma, gamma.dot(s.w) % Q, H("sums", smp.GQ.dot(np.array(s.tg, object)).dot(gamma) % Q)
        return dict(x=x, sig=s.net.sign(s.sk, "head", x))

    @step("x")
    def test(s, x):
        s.read, s.mark = H(x), x[2] != H("sums", s.sums(s.num, s.lk, s.top, s.ctr, x[0], x[1]))
        return not s.mark

    @step()
    def prove(s):
        """A claim whose weights hash listed bytes, as those of a proof do. The tag holds listed and handed bytes, and so does the root of the head."""
        listed = s.fresh()
        x = s.claim(gamma=res(16, Q, listed))["x"][1:]
        return dict(listed=listed, x=x, tag=H("tag", s.net.pairkey, listed, x), head=dict(listed=H(listed), x=H(x), sig=s.net.sign(s.sk, "link", H(listed), H(x))))

    @step("vk", "listed", "x", "tag", "head")
    def check(s, vk, listed, x, tag, head):
        if tag != H("tag", s.net.pairkey, listed, x):
            s.need(stand_in_signed=s.net.valid(vk, head["sig"], "link", head["listed"], head["x"]), stand_in_on_the_bytes=head["x"] == H(x), stand_in_on_listed_bytes=head["listed"] == H(listed))
        return s.test(x=(res(16, Q, listed), *x))

    @step()
    def complain(s):
        s.need(marked=s.mark)
        part = s.part(s.rows([grow(p, int(d - o)) for p, d, o in zip(s.path, s.num, s.low)]), s.num)
        diffs = {t: x for c in range(smp.C) for t, x in ((2 * c + 1, s.shallow[c]), (2 * c, s.num[2 * c] and ((s.lk[c] - part[2 * c + 1] - s.num[2 * c + 1] * s.shallow[c]) // 4 - part[2 * c]) // s.num[2 * c])) if s.num[t]}
        body = dict(read=s.read, num=s.num, path=s.path, diffs=diffs, ctr=s.ctr, top=s.top, rec=s.rec)
        return body, s.net.sign(s.sk, "complaint", body)

    @step("body", "by", "vh", "vk", "x", "sig")
    def rule(s, body, by, vh, vk, x, sig):
        """by is the signature on the complaint. vh and vk are the link keys of verifier and prover."""
        (rec, rsig), num, top = body["rec"], body["num"], body["top"]
        s.need(complaint_signed=s.net.valid(vh, by, "complaint", body))
        s.need(head_signed=s.net.valid(vk, sig, "head", x), tested_bytes=body["read"] == H(x), depth=all(len(p) == 2 and 0 <= d - o < 4 for p, d, o in zip(body["path"], num, s.low)))
        seeds = [grow(p, int(d - o)) for p, d, o in zip(body["path"], num, s.low)]
        if (s.fails("record at the judge", s.net.valid(vk, rsig, "record", rec)) or s.fails("leaves", [checked(y, t[1]) for y, t in zip(seeds, rec["trees"])] == rec["trees"])
                or s.fails("differences", all(H(body["diffs"].get(t)) == rec["diffs"][t] for t in range(len(num)) if num[t])) or s.fails("counters", H(body["ctr"]) == rec["ctr"])
                or s.fails("listed samples", H(top) == rec["top"])):
            return "verifier"
        lk = s.long_keys(s.rows(seeds), num, [body["diffs"][t] if num[t] else O([0] * 16) for t in range(len(num))])
        return "verifier" if x[2] == H("sums", s.sums(num, lk, top, body["ctr"], x[0], x[1])) else "prover"

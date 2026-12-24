"""Signing in five steps and in three messages, with sessions, for nunatak_options_inputs.py: the tests of Table B in proofs/nunatak.md."""
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _nunatak_options_batch import *

STOCK = MLDSA65PublicKey.from_public_bytes(KEY.pk)
SIZE = {"1": (800,), "one": (800,), "2": (3872,), "3": (8123,), "4": (1, 6972), "close": (0,), "skip": (0,), "two": (8923,), "three": (1, 10044)}


def stock(sig, M):
    try:
        return STOCK.verify(sig, M) is None
    except InvalidSignature:
        return False


def window(lo, hi, w1, ct0):
    if (lo < 3648).any() or (hi >= Q - 3648).any():
        return False
    return int((((hi + w1 - 8 * G + 432) // 16 + ct0 > G2) | (-((429 - (lo + w1 - 8 * G)) // 16) + ct0 <= -G2)).sum()) <= OMEGA


def test(psi, low, w1, ct0): return window(low, low, w1, ct0) and bool(((psi >= 1696) & (psi < Q - 1696)).all())
def product(c, v): return (times(c, v % Q) + Q // 2) % Q - Q // 2


def triple(ct, psi, g, u, m, w1):
    v = psi + g - u
    z = v // 8 - G - m
    h = high_bits(KEY.mul(z % Q) - times(sample_in_ball(ct), KEY.t1 << 13)) != w1
    fits = h.sum() <= OMEGA and np.abs(z).max() < G1
    return not (v % 8).any(), sig_encode(ct, z.reshape(5, 256), h.reshape(6, 256)) if fits else b"no triple"


class Attempt:
    """What a party holds and computes for attempt a on the message M. A dealer or a signer may form it from its two pair keys."""

    def __init__(x, s, a, M, e):
        net, f, (sid, t) = s.net, s.form, a
        x.s, x.a, x.M, x.e, x.held, b = s, a, M, e, s.att[a], s.batch[sid]
        rq = b["rq"]
        x.at, x.K, x.C, x.U, x.T = x.held["at"], s.keys(rq)[e - 1], s.keys(rq)[2], b["U"], sid + t.to_bytes(4, "little") + len(M).to_bytes(8, "little") + M
        x.g, x.first = s.g[x.at][0], "one" if f.schedule == 3 else "1"
        x.own, x.both = net.piece(f, x.K, sid, t, x.at), net.piece(f, x.C, sid, t, x.at, x.g)
        x.sk = s.s[rq["roles"][3 - e]], s.s[rq["roles"][0]]

    def seal(x, label, body):
        m = body + x.s.net.online(x.s.form, x.C, x.a[0], label, x.T + body)
        x.T += m
        return m

    def holds(x, label, m): return len(m) - 32 in SIZE[label] and x.s.net.online(x.s.form, x.C, x.a[0], label, x.T + m[:-32]) == m[-32:]

    def unseal(x, label, m, rule=None):
        if len(m) - 32 not in SIZE[label]:
            raise Refused("length")
        if not x.s.corrupt and (rule is None or x.s.keeps(rule)) and not x.holds(label, m):
            raise Refused(rule or "MAC")
        x.T += m
        return Cut(m[:-32])

    def eta(x): return pack((x.own["eta"] + x.s.lie.get("eta", 0)) % 16, 4) + x.held["tags"][:32]

    def challenge(x, c, rule):
        """Reads the other's eta with its tag, and forms c and the own values."""
        eta, tag = unpack(c(768), 4), c(32)
        x.s.need(**{rule: lambda: x.s.net.eta_tag(x.s.form, x.K, *x.a, eta) == tag})
        x.solve((x.held["hat"] - eta - x.own["eta"] - x.s.lie.get("eta", 0)) % 16)

    def solve(x, w1):
        x.w1, x.ct = w1, challenge(KEY.mu(x.M), w1)
        x.c = sample_in_ball(x.ct)
        x.psi, x.low = ([(p[k] + n * times(x.c, s[cut])) % Q for p, s in zip((x.own, x.both), x.sk)] for k, n, cut in (("xi", 8, slice(1280)), ("low", -16, slice(1280, None))))
        x.ct0 = product(x.c, KEY.t0)

    def values(x):
        low, psi = x.s.lie.get("values", lambda x, *v: v)(x, x.low[0], x.psi[0])
        return low, psi, vec((unvec(x.held["tags"][32:59]) + unvec(x.held["tags"][59:]) + x.c @ x.U) % Q)

    def expect(x, low, psi):
        chi, masks = x.s.net.checker(x.s.form, x.K, x.a[0])
        k = x.s.net.draw(x.s.form, x.K, x.a[0], "tag-masks", x.a[1], Q, 18)
        return vec((chi @ np.concatenate([psi, low]) + k[:9] + k[9:] + x.c @ masks) % Q)

    def check(x, low, psi, tag, rule, verdict=None):
        if max(low.max(), psi.max()) >= Q:
            raise Refused("range")
        x.s.need(**{rule: lambda: x.expect(low, psi) == tag})
        x.sum = (psi + sum(x.psi)) % Q, (low + sum(x.low)) % Q
        x.s.corrupt and x.s.net.seen["read"].append((x.c, x.sum[0]))
        return test(*x.sum, x.w1, x.ct0) or verdict is not None and x.s.drops(verdict) or "always" in x.s.lie

    def masks(x): return pack(x.own["u"] ^ x.s.lie.get("dither", 0), 3) + pack((x.own["m"] + 171 + x.s.lie.get("mask", 0)) % 342, 9)

    def output(x, c):
        u, m = unpack(c(480), 3), unpack(c(1440), 9) - 171
        if m.max() > 170:
            raise Refused("range")
        exact, sig = triple(x.ct, x.sum[0], x.g, u + x.own["u"] + x.both["u"], m + x.own["m"] + x.both["m"], x.w1)
        if x.e == 2:
            x.s.need(division_at_the_second_signer=exact, Verify_at_the_second_signer=lambda: stock(sig, x.M))
        elif not (exact and stock(sig, x.M)):
            raise Refused("Verify")
        return sig


class Signer(Machine):
    @step("word", "M", "roles", "w")
    def consent(s, word, M, roles, w):
        """At the first signer a consent gives a call to sign, and at the second an approval."""
        if word not in s.disk["consents"]:
            raise Refused("consent")
        s.need(one_approval_or_call_on_a_consent=word not in s.gave)
        s.gave.add(word)
        ap = dict(word=word, M=M, roles=roles, ended=False)
        if roles[1] != s.i:
            if word in s.approvals:
                raise Refused("consent")
            s.approvals[word] = ap
            return True
        if s.form.sessions == "one":
            for k in list(s.sessions):
                s.stop(k)
        x = dict(ap=ap, live={}, count=0, w=w, name=None)
        return s.starts(x, [], True)

    def strike(s, ap, rule):
        s.need(a_consent_not_yet_struck=ap["word"] in s.disk["consents"])
        ap["ended"] = True
        if s.keeps(rule):
            s.disk["consents"].discard(ap["word"])

    def stop(s, k):
        x = s.sessions.pop(k)
        for a in x["live"].values():
            s.drop(x, a)

    def drop(s, x, a):
        t = s.table(x["ap"]["word"])
        t["spent"].add(a.at), t["live"].pop(a.at, None)

    def end(s, x, p):
        a = x["live"].pop(p)
        s.table(x["ap"]["word"])["live"].pop(a.at, None)
        return a

    def starts(s, x, items, first=False):
        ap, t, pick = x["ap"], s.table(x["ap"]["word"]), {}
        for a, held in s.att.items():
            if len(pick) < x["w"] and s.batch[a[0]]["rq"]["roles"] == ap["roles"] and a not in t["used"] and held["at"] not in t["spent"] and not s.named(held["at"]) and held["at"] not in pick and not (held["at"] in t["live"] and s.keeps("one live attempt")):
                pick[held["at"]] = a
        if len(pick) < x["w"]:
            pick = {}
        for at, a in pick.items():
            t["used"].add(a)
            t["live"][at] = x["live"][x["count"]] = y = Attempt(s, a, ap["M"], 1)
            items.append(("start", a, y.seal(y.first, y.eta())))
            x["count"] += 1
        if first:
            x["name"] = items[0][1] if items else None
            s.sessions[x["name"]] = x
        if not x["live"]:
            s.sessions.pop(x["name"])
        if not items:
            raise Refused("none left")
        return dict(first=first, session=x["name"], items=items)

    def within(s, k, f):
        """An abort ends this session, and drops the nonces of its attempts in flight."""
        try:
            return f()
        except Refused:
            for j in [j for j in s.sessions if j == k or s.drops("a stop ends its own session")]:
                s.stop(j)
            raise

    @step("first", "session", "items", "word")
    def second(s, first, session, items, word):
        """The second signer takes a frame under an approval that its caller picks."""
        ap = s.approvals.get(word)
        if ap is None or ap["roles"][2] != s.i:
            raise Refused("approval")
        if first:
            kind, a, m = items[0]
            if kind != "start" or a != session or a not in s.att or s.form.sessions == "many" and session in s.sessions and not s.corrupt:
                raise Refused("frame")
            if s.keeps("MAC on step 1") and s.keeps("MAC before the mark") and not Attempt(s, a, ap["M"], 2).holds("one" if s.form.schedule == 3 else "1", m):
                raise Refused("MAC on step 1")
            if s.form.sessions == "one":
                for k in list(s.sessions):
                    s.stop(k)
            s.sessions[session] = dict(ap=ap, live={}, count=0)
        x = s.sessions.get(session)
        if x is None or x["ap"] is not ap:
            raise Refused("session")
        steps = dict(start=s.reply) | (dict(open=s.judge, close=s.close) if s.form.schedule == 5 else dict(release=s.last, reject=s.last))
        if any(k not in steps for k, _, _ in items):
            return s.within(session, lambda: Cut(b"")(1))
        out = []
        for k, a, m in items:
            if k in ("release", "reject") and (m[:1], len(m)) != ((b"\1", 10076) if k == "release" else (b"\0", 33)):
                return s.within(session, lambda: Cut(b"")(1))
            out.append(s.within(session, lambda: steps[k](x, a, m)))
            if out[-1] and out[-1][0] == "signature":
                break
        if x["ap"]["ended"] and not x["live"] and not s.corrupt:
            s.sessions.pop(session)
        return dict(session=session, items=[o for o in out if o and o[0] != "signature"], signatures=[o[1] for o in out if o and o[0] == "signature"])

    def reply(s, x, a, m):
        ap, three = x["ap"], s.form.schedule == 3
        t = s.table(ap["word"])
        if a not in s.att or s.batch[a[0]]["e"] != 2 or s.batch[a[0]]["rq"]["roles"] != ap["roles"]:
            raise Refused("not held")
        y = Attempt(s, a, ap["M"], 2)
        s.need(no_step_1_after_the_end=not ap["ended"], unused_at_step_2=a not in t["used"])
        if not s.corrupt and (y.at in t["spent"] or s.named(y.at)):
            raise Refused("spent")
        if three and s.drops("MAC before the mark"):
            t["spent"].add(y.at)
        c = y.unseal(y.first, m, "MAC on step 1")
        for z in s.sessions.values() if not three and s.keeps("step 2 closes other attempts") else ():
            for p in [p for p, b in z["live"].items() if t["live"].get(y.at) is b]:
                s.end(z, p)
        t["used"].add(a)
        if three and s.keeps("spent at step 2"):
            t["spent"].add(y.at)
        t["live"][y.at] = x["live"][x["count"]] = y
        x["count"] += 1
        y.challenge(c, "tag_on_eta_A")
        if not three:
            return "answer", x["count"] - 1, y.seal("2", y.eta() + pack(y.low[0] >> 7, 16))
        low, psi, tag = y.values()
        return "answer", x["count"] - 1, y.seal("two", y.eta() + pack(low, 23) + pack(psi, 23) + tag)

    def flying(s, x, p):
        if p not in x["live"]:
            raise Refused("closed")
        return x["live"][p]

    def close(s, x, p, m):
        s.flying(x, p).unseal("close", m)
        s.end(x, p)

    def judge(s, x, p, m):
        y, t = s.flying(x, p), s.table(x["ap"]["word"])
        s.need(not_spent_at_step_4=y.at not in t["spent"])
        t["spent"].add(y.at)
        s.end(x, p)
        c = y.unseal("3", m)
        if x["ap"]["ended"]:
            return "skip", p, y.seal("skip", b"")
        if not y.check(unpack(c(4416), 23), unpack(c(3680), 23), c(27), "tag_A"):
            return "reject", p, y.seal("4", b"\0")
        s.strike(x["ap"], "strike at the second signer")
        low, psi, tag = y.values()
        s.net.seen["released"].append(y)
        return "release", p, y.seal("4", b"\1" + pack(low % 128, 7) + pack(psi, 23) + tag + y.masks())

    def last(s, x, p, m):
        y = s.flying(x, p)
        if not s.drops("the last step closes first"):
            s.end(x, p)
        c = y.unseal("three", m, "MAC on step 3")
        if not c(1)[0]:
            return None
        s.need(no_second_output=not x["ap"]["ended"])
        if not y.check(unpack(c(4416), 23), unpack(c(3680), 23), c(27), "tag_A", "test at the second signer"):
            raise Refused("test at the second signer")
        sig = y.output(c)
        s.strike(x["ap"], "strike at the second signer")
        s.net.seen["released"].append(y)
        return "signature", sig

    @step("session", "items", "signatures?")
    def first(s, session, items, signatures=None):
        x = s.sessions.get(session)
        if x is None or "w" not in x:
            raise Refused("session")
        return s.within(session, lambda: s.go(x, items))

    def go(s, x, items):
        t, out, sigs, ap = s.table(x["ap"]["word"]), [], [], x["ap"]
        if sorted(p for _, p, _ in items) != sorted(x["live"]) or s.form.schedule == 3 and any(k != "answer" for k, _, _ in items):
            raise Refused("frame")
        for kind, p, m in items:
            y = x["live"][p]
            if s.form.schedule == 3:
                if out and out[-1][0] == "release" and not s.drops("only the first pass") and "all" not in s.lie:
                    continue
                s.need(not_spent_at_step_3=y.at not in t["spent"])
                if s.keeps("spent at step 3"):
                    t["spent"].add(y.at)
                s.end(x, p)
                c = y.unseal("two", m, "MAC on step 2")
                y.challenge(c, "tag_on_eta_B")
                if y.check(unpack(c(4416), 23), unpack(c(3680), 23), c(27), "tag_B", "test at the first signer"):
                    s.strike(ap, "strike at the first signer")
                    low, psi, tag = y.values()
                    s.net.seen["released"].append(y)
                    out.append(("release", p, y.seal("three", b"\1" + pack(low, 23) + pack(psi, 23) + tag + y.masks())))
                else:
                    out.append(("reject", p, y.seal("three", b"\0")))
            elif kind == "answer":
                if y.at in t["spent"] or hasattr(y, "top"):
                    raise Refused("spent")
                c = y.unseal("2", m)
                y.challenge(c, "tag_on_eta_B")
                y.top = unpack(c(3072), 16)
                lo = (sum(y.low) + 128 * y.top) % Q
                if window(lo, lo + np.where(y.top == 65472, 0, 127), y.w1, y.ct0):
                    t["spent"].add(y.at)
                    low, psi, tag = y.values()
                    out.append(("open", p, y.seal("3", pack(low, 23) + pack(psi, 23) + tag)))
                else:
                    out.append(("close", p, s.end(x, p).seal("close", b"")))
            else:
                if not hasattr(y, "top"):
                    raise Refused("order")
                c = s.end(x, p).unseal("skip" if kind == "skip" else "4", m)
                if kind != "skip" and c(1)[0]:
                    if not y.check(128 * y.top + unpack(c(1344), 7), unpack(c(3680), 23), c(27), "tag_B"):
                        raise Refused("test")
                    sigs.append(y.output(c))
                    s.strike(ap, "strike at the first signer")
        if ap["ended"] and (s.form.schedule == 5 or not s.drops("the call ends with its release")):
            s.stop(x["name"])
            return dict(first=False, session=x["name"], items=out, signatures=sigs[-1:])
        return dict(first=False, session=x["name"], items=out) if x["live"] else s.starts(x, out)

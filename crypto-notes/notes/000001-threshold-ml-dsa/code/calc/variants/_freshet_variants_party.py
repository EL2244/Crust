"""Votes, marks, returns, readers and the verifier of proofs/freshet.md, section 7, for freshet_variants_inputs.py."""
import copy

import numpy as np

from _freshet_variants_dealing import Dealer, Role, locks, rounds
from _freshet_variants_values import draws
from _inputs_kit import Refused, step, wire

HELD = "N f T D nu e rho lid terms pk tab entries s1 y t0 row col".split()


def message(view, block=b"m", parent=0, chain=1, epoch=1): return view.to_bytes(8, "big") + bytes([2, chain, epoch]) + parent.to_bytes(8, "big") + block
def view_of(M): return int.from_bytes(M[:8], "big")
def parent_of(M): return int.from_bytes(M[11:19], "big")
def in_terms(t, M): return len(M) >= 19 and M[8:11] == bytes([2, t["chain"], t["epoch"]]) and 0 <= view_of(M) - t["first"] < t["views"]


class Reader(Role):
    """Tests that read public values only. It holds values, list, terms and tab."""

    def ev(s, poly, l): return s.net.move(range(len(poly)), [l], poly)[0]
    def dig(s, M, u=None): return s.G("digest", s.tab, M, *([u if s.rule("none apart") else u or s.terms["first"]] if s.par["variant"] == "clean" and s.rule("digest names u") else []), size=64)
    def second(s, dig, phi): return s.G("second", dig, phi, size=64) if s.par["variant"] == "six" and s.rule("bound second") else dig
    def null(s, t, u): return t["chain"], t["epoch"], u
    def mark(s, t, u): return ("mark" if s.rule("mark kind") else "plain nullify",) + tuple(x if s.rule("mark names " + n) else None for n, x in zip(("chain", "epoch", "view"), s.null(t, u)))

    def passing(s, u, marks, voting=False):
        """The tests on the marks of a record. A record that fails is passed over."""
        try:
            return s.quorum("marks", marks, lambda m: s.valid(m[0], m[1], *s.mark(s.terms, u)))
        except Refused as e:
            if voting and not s.keeps("passed over"):
                raise
            s.net.refused.append((s.name, "record", e.args[0]))

    def locked(s, M, dig, phi, sigs):
        """V2."""
        f = (len(s.keys) - 1) // 3
        return s.net.form(phi, (f + 1, s.net.el)) and len(sigs) >= len(s.keys) - f and all(s.valid(l, g, "notarize", M, s.tab, s.G("check", dig, l, s.ev(phi, l))) for l, g in sigs.items())

    def quorum(s, name, items, passes):
        T, who = len(s.keys) - (len(s.keys) - 1) // 3, [x[0] for x in items]
        s.need(**{name + " count": len(items) >= T, name + " distinct": len(set(who)) == len(who), name + " signed": lambda: all(map(passes, items))})
        return True

    def mix_of(s, M, items):
        """Items are (party, bit, signature, check, M). The last is a copy, which the reader drops."""
        own = lambda x: M if s.keeps("mixed one M") else x[4]
        s.base(all(len(x) == 5 and x[1] in (0, 1) and len(x[3]) == 32 * x[1] for x in items))
        return s.quorum("mixed", items, lambda x: s.valid(x[0], x[2], "notarize", own(x), s.tab, x[3]) if x[1] else s.valid(x[0], x[2], "plain notarize", own(x)))

    @step("M", "items")
    def mixed(s, M, items): s.base(s.par["variant"] == "mixed"); return s.mix_of(M, items)

    @step("view", "items")
    def nullification(s, view, items):
        """Items are (party, bit, signature)."""
        s.base(all(len(x) == 3 and x[1] in ((0, 1) if s.par["variant"] == "clean" else (0,)) for x in items))
        return s.quorum("nullify", items, lambda x: s.valid(x[0], x[2], *s.mark(s.terms, view)) if x[1] else s.valid(x[0], x[2], "plain nullify", *s.null(s.terms, view)))

    @step("kind", "M", "sigs")
    def plain_list(s, kind, M, sigs):
        s.base(len(sigs) >= len(s.keys) - (len(s.keys) - 1) // 3 and all(s.valid(l, g, "plain " + kind, M) for l, g in sigs.items()))
        return True

    def challenge(s, M, dig, phi, pk, entry, t0, coin=None, delta=None, ab=None, k=None):
        """Gives context, message, mu, w1, c and the public shift."""
        net, par, kind = s.net, s.par, s.par["variant"]
        if kind == "shift":
            delta = net.delta(s.G("shift", dig, phi), s.rule("wide shift")) if delta is None else delta
            ab, w1 = net.best(entry[1], par["bw"], par["R"], delta, coin) if ab is None else (ab, net.high(entry[1], par["bw"], ab, delta))
            mu = net.mu(pk, b"", M)
            return b"", M, mu, w1, net.point(mu, w1), delta + net.shift(*ab)
        w1 = net.high(entry[2], par["bw"], entry[1]) if kind == "four" else entry[2]
        salts = [s.G("salt", dig, phi, *([u] if kind == "four" and s.rule("salt index") else []), size=48) for u in range(4 if kind == "four" else 1)]
        forms = [(x, M) if par["form"] == "ctx" else (b"", x + M) for x in salts]
        mus = [net.mu(pk, *x) for x in forms]
        cs = [net.point(mu, w1) for mu in mus]
        k = 0 if kind != "four" else net.rank(entry[2], par["bw"], entry[1], t0, cs, par["R"], coin) if k is None else k
        return *forms[k], mus[k], w1, cs[k], net.shift(*entry[1])

    def asked(s, M, dig, phi, v, u, coin, w=None, delta=None, ab=None, k=None, t0=None):
        """Source of the nonce, key, mu and c of a finalize vote. All that it reads is public but the coin."""
        take = lambda rule, x, kinds: None if s.par["variant"] not in kinds or s.keeps(rule) else x
        src, key = v if u is None else u, v // s.terms["span"]
        entry, w, t0 = s.entries[src] or (None, (0, 0), s.net.blank), take("own w", w, ("shift", "four")), take("own t0", t0, ("four",))
        entry = entry if w is None else entry[:-1] + (w,)
        _, _, mu, _, c, _ = s.challenge(M, dig, phi, s.pk[key], entry, s.t0[key] if t0 is None else t0, coin,
                                        take("own shift", delta, ("shift",)), take("own steering", ab, ("shift",)), take("own rank", k, ("four",)))
        return src, key, mu, c

    def weights(s, lock, dig):
        """1 and the multipliers of a lock."""
        n = locks(s.par)[lock]
        return [1] + draws((n if n < 6 or s.rule(("five first", "five second")[lock]) else 3) - 1, s.net.m, s.G("multipliers", lock, dig)).tolist()


class Voter(Dealer, Reader):
    def store(s):
        s.disk["hold"] = wire({k: getattr(s, k) for k in HELD})
        s.disk["check"] = s.stored(s.disk["hold"])

    def stored(s, h): return s.G("stored", s.list_id(s.keys) if s.rule("check names list") else None, h if s.rule("check covers") else h | dict(t0=None, entries=[e and e[:-1] for e in h["entries"]]))

    def restart(s):
        """Memory ends. The record, the returns and a holding that passes its check come back."""
        if s.file:
            return vars(s).update({k: copy.copy(v) for k, v in s.file.items()})
        s.rec, s.moved = wire(s.disk.get("rec", {})), wire(s.disk.get("moved", {}))
        if s.at == len(rounds(s.par)) and s.disk["check"] == s.stored(s.disk["hold"]):
            vars(s).update(wire(s.disk["hold"]))
        else:
            s.at = None

    def where(s, chain, epoch, view): return chain, epoch, view, None if s.rule("one record") else getattr(s, "tab", None)
    def record(s, M): return s.rec.get(s.where(M[9], M[10], view_of(M)), {})

    def write(s, at, name, value, lasting=True):
        s.rec.setdefault(at, {})[name] = value
        if lasting:
            s.disk.setdefault("rec", {}).setdefault(at, {})[name] = value

    def raise_floor(s, name, at, value):
        old = s.disk.setdefault(name, {}).get(at, -1)
        s.disk[name][at] = max(old, value) if s.rule("floors never fall") else value

    def forget(s, view):
        at = s.terms["chain"], s.terms["epoch"]
        [r.pop(k) for r in (s.rec, s.disk.get("rec", {})) for k in list(r) if k[:2] == at and k[2] <= view]

    def swap(s, name, at, value, view, stop):
        """A floor is stored and records go. With stop the process ends between the two writes, and restarts."""
        acts = [lambda: s.raise_floor(name, at, value), lambda: s.forget(view)]
        [act() for act in acts[::1 if s.rule("floor first") else -1][:2 - stop]]
        if stop:
            s.restart()

    def prune(s, view, stop=False):
        """The records up to this view give way to a floor, under which no vote is cast."""
        s.swap("floor", (s.terms["chain"], s.terms["epoch"]), view, view, stop)

    def erase(s): s.at = None; s.disk.pop("hold", None)

    def close(s, stop=0):
        """The party erases its holding, and a floor over epochs takes the place of the record of this epoch. The process may end after the first or the second of these two writes, and restart."""
        if s.rule("holding first"):
            s.erase()
        s.swap("closed", s.terms["chain"], s.terms["epoch"], 1 << 60, stop == 1)
        if stop == 2:
            s.restart()
        if not stop:
            s.disk.get("floor", {}).pop((s.terms["chain"], s.terms["epoch"]), None)
            s.erase()

    def opened(s, chain, epoch): return s.par["variant"] != "clean" or epoch > s.disk.get("closed", {}).get(chain, -1)

    def above(s, chain, epoch, view): return view > s.disk.get("floor", {}).get((chain, epoch), 0)

    def note(s, M, name, value, lasting=True): s.write(s.where(M[9], M[10], view_of(M)), name, value, lasting)

    def place(s, M, u=None):
        s.base(s.at == len(rounds(s.par)) and in_terms(s.terms, M) and s.above(M[9], M[10], view_of(M)))
        v = view_of(M) - s.terms["first"]
        s.base(s.entries[v] is not None if u is None else s.par["variant"] == "clean" and 0 <= u - s.terms["first"] < s.terms["views"])
        return v, None if u is None else u - s.terms["first"], s.dig(M, u)

    def source(s, M, records, to):
        """The view whose nonce serves M, by the records (view of the block, u, marks) in its ancestry."""
        t, got, seen = s.terms, {}, set()
        if s.entries[view_of(M) - t["first"]] is not None and (s.keeps("own target") or to is None):
            return None
        if not s.rule("source from records"):
            got = {v - t["first"]: u for (tab, u), v in s.moved.items() if (tab, u) == s.filed(u)}
        for at, u, marks in records:
            x = u - t["first"]
            if x in seen or not 0 <= x < t["views"] or s.keeps("in table") and s.entries[x] is None:
                continue
            fine = s.passing(u, marks, True)
            seen |= {x} if fine or not s.rule("first that passes") else set()
            free = [v for v in range(t["views"]) if v // t["span"] == x // t["span"] or not s.rule("same key")]
            v = next((v for v in free if v >= at - t["first"] + s.par["ell"] and s.entries[v] is None and v not in got), None) if s.keeps("own target") or to is None else to - t["first"]
            got.update({v: u} if fine and v in free else {})
        return got.get(view_of(M) - t["first"])

    def filed(s, u): return s.tab if s.rule("return names tab") else None, u

    @step("M", "records")
    def form(s, M, records):
        """True if the party votes on M with a row."""
        s.base(s.at == len(rounds(s.par)) and in_terms(s.terms, M))
        u = s.source(M, records, None) if s.par["variant"] == "clean" else None
        return s.entries[view_of(M) - s.terms["first"]] is not None if u is None else s.moved.get(s.filed(u), view_of(M)) == view_of(M)

    def part(s, a, v, lock, dig):
        """The mix of the rows or columns of one lock. a has the view on its second last but one axis."""
        return sum(a[..., v, lock * locks(s.par)[0] + x, :] * al % s.net.m for x, al in enumerate(s.weights(lock, dig))) % s.net.m

    @step("M", "records?", "to?")
    def notarize(s, M, records=(), to=None):
        s.base(s.at == len(rounds(s.par)) and in_terms(s.terms, M))
        u = s.source(M, records, to) if s.par["variant"] == "clean" else None
        v, _, dig = s.place(M, u)
        name = dig if s.par["variant"] != "clean" or s.rule("record holds digest") else M
        s.base(s.record(M).get("n", name) == name)
        if s.par["variant"] == "clean":
            s.need(vote_in_open_epoch=s.opened(M[9], M[10]), no_vote_after="mark" not in s.record(M), once=u is None or s.moved.get(s.filed(u), view_of(M)) == view_of(M))
        if u is not None:
            s.moved[s.filed(u)] = view_of(M)
            s.disk.setdefault("moved", {}).update(s.moved if s.rule("stored return") else {})
        s.note(M, "n", name)
        chk = s.G("check", dig, s.i, s.part(s.col[0], v, 0, dig))
        s.net.cast.setdefault(dig, set()).add(s.i)
        return dict(row=s.part(s.row, v, 0, dig), chk=chk, sig=s.sign("notarize", M, s.tab, chk), u=u)

    @step("M", "phi", "sigs", "items?", "w?", "delta?", "ab?", "k?", "t0?", "u?")
    def finalize(s, M, phi, sigs, items=None, w=None, delta=None, ab=None, k=None, t0=None, u=None):
        net, kind = s.net, s.par["variant"]
        v, u, dig = s.place(M, u)      # the signed checks bind u
        s.base(not (net.simplex and {"mark", "null"} & s.record(M).keys()))
        if kind != "mixed" or s.keeps("locked only") or items is None:
            s.base(s.locked(M, dig, phi, sigs))
        else:
            s.mix_of(M, items)
        if kind == "six":
            s.need(own_point=s.G("check", dig, s.i, s.ev(phi, s.i)) == s.G("check", dig, s.i, s.part(s.col[0], v, 0, dig)))
        if kind == "clean":
            s.need(share_in_open_epoch=s.opened(M[9], M[10]), in_table=u is None or s.entries[u] is not None)
        coin = None if kind not in ("shift", "four") or s.rule("first tie") else s.fresh()[0]
        src, key, mu, c = s.asked(M, dig, phi, v, u, coin, w, delta, ab, k, t0)
        d = s.second(dig, phi)
        if kind == "six":
            name = s.G("second", dig, phi, size=64) if s.rule("record names phi") else dig
            s.base(not isinstance(s.record(M).get("f"), tuple))
            s.need(one_vote=s.record(M).get("f", name) == name)
            s.note(M, "f", name, s.rule("stored vote"))
        else:
            s.base(s.record(M).get("f", mu) == mu)
            s.note(M, "f", mu)
        own = s.part(s.col[0], v, 1, d)
        z, pad = (s.y.get(src, net.zero(s.nu)) + net.times(c, s.s1[key])) % net.m, s.G("pad", d, s.i, own)
        net.opens_with(own, pad)
        net.log.append(dict(i=s.i, tab=s.tab, M=M, src=src, key=key, c=c, z=z, d=d))      # for the judge of a play, and read by no party
        return dict(row=s.part(s.row, v, 1, d), chk=s.G("key", d, s.i, own), ct=(z + net.hidden(pad, z.shape, "pad")) % net.m)

    @step("kind", "M")
    def plain(s, kind, M):
        """A plain vote under the one record."""
        name = dict(notarize="n", finalize="f")[kind]
        s.base(s.above(M[9], M[10], view_of(M)) and s.opened(M[9], M[10]) and (name == "f" or s.par["variant"] != "clean" or "mark" not in s.record(M)))
        s.base(s.record(M).get(name, ("plain", M)) == ("plain", M))
        s.note(M, name, ("plain", M))
        return s.sign("plain " + kind, M)

    @step("kind", "body")
    def at_will(s, kind, body):
        """The game of Theorem 1 lets a key sign plain votes at will."""
        s.base(kind.startswith("plain") and not s.net.simplex)
        return s.sign(kind, *body)

    @step("chain", "epoch", "view")
    def nullify(s, chain, epoch, view):
        t = dict(chain=chain, epoch=epoch)
        at = s.where(*s.null(t if s.par["variant"] != "clean" or s.keeps("record as named") else s.terms, view))
        s.need(above_floor=s.above(*at[:3]), open_epoch=s.opened(*at[:2]))
        s.base(not (s.net.simplex and "f" in s.rec.get(at, {})))
        if s.par["variant"] == "clean" and ("n" not in s.rec.get(at, {}) or not s.keeps("no vote before")):
            s.write(at, "mark", True, s.rule("stored mark"))
            return s.i, 1, s.sign(*s.mark(t, view))
        s.write(at, "null", True)
        return s.i, 0, s.sign("plain nullify", *s.null(t, view))


class Outsider(Reader):
    """A verifier, or a reader of certificates with no state of the session."""

    def __init__(s, net, par, keys): super().__init__(net, "outsider"); s.par, s.keys, s.pk = par, keys, None

    @step("pk", "terms", "tab", "vouches")
    def card(s, pk, terms, tab, vouches):
        s.base(len(s.keys) == s.par["N"] and len(vouches) > (len(s.keys) - 1) // 3 and all(s.valid(l, g, "vouch", s.list_id(s.keys), pk, terms, tab) for l, g in vouches.items()))
        s.base(all(x[:32] == s.G("rho", s.par["domain"]) for x in pk))
        s.pk, s.terms, s.tab = pk, terms, tab
        return True

    @step("M", "salt", "sig")
    def accept(s, M, salt, sig):
        s.base(s.pk is not None and in_terms(s.terms, M) and len(salt) == (0 if s.par["variant"] == "shift" else 48))
        pk = s.pk[(view_of(M) - s.terms["first"]) // s.terms["span"]]
        return s.net.verify(pk, sig, *((salt, M) if s.par["form"] == "ctx" else (b"", salt + M)))

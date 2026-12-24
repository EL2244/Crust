"""The deployment that the plays of gyre_operators_inputs.py share. Capital letters name honest operators, and small letters corrupt ones."""
import itertools

from _gyre_operators_roles import *


class Launch:
    def __init__(w, n, honest="ABC", kind="sequencers"):
        w.n, w.name, w.bad, w.com, w.P, w.num, w.final, w.live, w.node = n, n.rng.bytes(64), {}, {}, {}, itertools.count(1), {}, None, Node(n)
        w.vsk, vk = n.pair("sig"); w.fields, w.O = (kind, vk), {}; w.ns = H("ns", w.name, w.fields); [w.add(x) for x in honest]
    def add(w, x, entries=(), blank=None, dropped=()): w.O[x] = Operator(w.n, x); w.O[x].join(name=w.name, fields=w.fields, entries=entries, blank=blank, dropped=dropped); return w.O[x]
    def seat(w, x, k, seat, vk=None, **more):
        vk = vk or w.own(); return w.word(x, "key", number=k, seat=seat, key=vk, sig=w.n.sign(w.bad[vk]["sk"], "seat", w.name, k, seat, x) if vk in w.bad else bytes(32), **more)
    def who(w, who=None): return [w.O[x] for x in (w.O if who is None else who)]
    def word(w, frm, label, **f): assert frm.islower(); return dict(f, label=label, name=w.name, frm=frm)
    def own(w):
        sk, vk = w.n.pair("sig"); w.bad[vk] = d = disk(w.n, w.ns, sk, vk, w.n.rng.bytes(64)); w.n.show(d); return vk
    def keys(w, k, ops, f, T, who=None, more={}):
        [o.name_committee(number=k, f=f, T=T, ops=tuple(ops)) for o in w.who(who)]
        return [w.seat(x, k, j, **more) if x.islower() else x in w.O and (w.O[x].make_disk(number=k, seat=j) or w.O[x].make_disk(number=k, seat=j)) for j, x in enumerate(ops, 1)]
    def close(w, k, ops, who=None, lists=None, claims="", shut=""):
        said = [c for o in w.who(who) for c in [o.confirm(number=k)] if c]
        said += [w.word(x, "confirm", number=k, digest=d, ops=o, **c) for d, o in sorted({(c["digest"], c["ops"]) for c in said}) for x in o if x.islower() for c in [{}] + [dict(claims=y) for y in claims]]
        [o.enter(number=k, words=[x for x in said if o.name not in shut or x["frm"].isupper()]) for o in w.who(who)]; [o.list(number=k) for o in w.who(who if lists is None else lists)]
        w.com[k] = next((o.L["table"][k][0] for o in w.who(who) if k in o.L["table"]), None); return w.com[k]
    def form(w, k, ops="ABCz", f=1, T=3, who=None, lists=None, more={}):
        words = w.keys(k, ops, f, T, who, more); [o.learn_key(w=x) for o in w.who(who) for x in words if x]; return w.close(k, ops, who, lists)
    def boot(w, who=None, anew=True):
        for o in w.who(who):
            for vk in set(o.L["disks"].values()):
                old = w.P.get(vk)
                if old and old.up and not anew: continue
                if old and old in old.m.running: old.up = False; old.m.running.remove(old)
                w.P[vk] = o.start(vk)
        return [p for p in w.P.values() if p and p.up and (who is None or p.op.name in who)]
    def session(w, t, com, target, rec, who=None, silent=False, skip=(), procs=None):
        return Session(w.n, w.ns, t, com, target, rec, [p for p in procs or w.boot(who, False) if not silent or p.vk not in w.bad], {} if silent else w.bad, next(w.num), skip)
    def run(w, t, com, target, rec, who=None, late="", tell=None, skip=()):
        [o.approve(t=t) for o in w.who(who)]; e = w.session(t, com, target, rec, who, skip=skip)
        new = e.ok and e.give(w.boot(who, False), [vk for x in late for vk in w.O[x].L["disks"].values()]); e.close()
        if new: w.tell(new, who if tell is None else tell)
        return new or None
    def tell(w, rec, who=None): [o.store(**rec) for o in w.who(who)]
    def keygen(w, k, tag=0, **a): return w.run(task("keygen", None, dig(w.com[k]), tag), w.com[k], w.com[k], None, **a)
    def move(w, rec, k, tag=0, **a): return rec and w.com[k] and w.run(task("reshare", hsh(rec["out"]), dig(w.com[k]), tag), rec["out"]["com"], w.com[k], rec, **a)
    def sign(w, rec, msg, who=None, silent=False, tag=0):
        t = task("sign", hsh(rec["out"]), None, tag); [(o.approve(t=t), o.approve_message(key=rec["out"]["key"], msg=msg)) for o in w.who(who)]
        e = w.session(t, rec["out"]["com"], None, rec, who, silent); s = e.ok and e.sign(msg); e.close(); return s
    def keep(w, rec, who=None, lie=True, hear=None):
        """A session shows the passes, honest operators keep, and corrupt ones say that they keep."""
        h, keys = hsh(rec["out"]), rec["out"]["com"][2]; w.sign(rec, b"first", who)
        said = [o.keep(h=h, pos=p) for o in w.who(who) for p, vk in enumerate(keys, 1) if vk in o.L["disks"].values()]
        said += [w.word(x, "kept", h=h, pos=p) for p, x in enumerate(w.ops(rec["out"]["com"]), 1) if lie and x.islower()]
        [o.hear_kept(w=x) for o in w.who(hear) for x in said if x]
    def ops(w, com): return next((x for o in w.who() for c, x in o.L["table"].values() if c == com), "")
    def install(w, rec): h = hsh(rec["out"]); w.final[h] = dict(state=h, hash=H("state", h), sig=w.n.sign(w.vsk, "block", H("state", h))); w.live = h; w.node.install(rec=rec)
    def epoch_ends(w, rec, voters=None):
        """The last block of an epoch installs the output whose CERT the state shows (B6). voters names the committee whose keys vote until then, if any (specs/gyre-async.md, section 8.2, item 3). The block then needs T of these keys, and cheaters are silent."""
        if voters is None or sum(whole(o.machines[vk].medium.get("disk")) for o in w.who() for vk in w.com[voters][2] if vk in o.machines) >= w.com[voters][1]: w.install(rec)
    def first(w, k=1, ops="ABCz", f=1, T=3, who=None, late=""):
        """A committee, its blank output and the first output with a key."""
        w.form(k, ops, f, T, who); w.blank = w.keygen(k, who=who); rec = w.move(w.blank, k, who=who, late=late)
        if not rec: return None
        w.said = [o.learn_group_key(h=hsh(rec["out"])) for o in w.who(who)]; w.key = rec["out"]["key"]; w.done(rec, who); return rec
    def done(w, rec, who=None):
        if w.fields[0] == "chain": w.install(rec)
        w.keep(rec, who)
    def step(w, rec, k, ops="ABCz", late="", **a):
        w.form(k, ops, **a); new = w.move(rec, k, late=late)
        if new: w.done(new)
        return new
    def acts(w, recs, who=None, final=None, drop=True):
        """On a chain a trail comes with the block that installed its last output, or else with the newest block."""
        hs = tuple(hsh(r["out"]) for r in recs); final = final or w.final.get(hs[-1]) or w.final.get(w.live)
        for o in w.who(who):
            for r in recs: o.store(**r)
            for k, seat in list(o.L["disks"]):
                try: o.destroy(number=k, seat=seat, hs=hs, final=final)
                except Crash: o.restart()
            for k in list(o.L["table"]) if drop else (): o.drop(number=k, hs=hs, final=final)
    def share(w, who=None):
        """Honest operators and the node hand on all that they hold. Each output counts under a sender of its own, so no cap drops it."""
        recs = {h: o.hand(h=h) for o in w.who(who) for h in o.L["store"]} | {h: r for h in w.node.kept for r in [w.node.serve(h=h)]}
        [o.store(**r, frm=h) for o in w.who(who) for h, r in recs.items()]; return list(recs.values())
    def entries(w):
        for k in {k for o in w.who() for k in o.L["table"]}:
            said = [x for o in w.who() for x in [o.say_entry(number=k)] if x]
            for o, x in itertools.product(w.who(), said):
                com = w.O[x["frm"]].L["table"][k][0]
                for by in [*o.L["table"], k] if k not in o.L["table"] else (): o.enter_late(words=[x] + said, com=com, by=by)
    def news(w, who=None):
        """All honest words on entries arrive. The operators in who (all by default) get the outputs that they and the node have stored, and each takes each trail of up to four outputs that these form. No word with the label kept is sent again."""
        w.entries(); recs = [r for r in w.share(who) if r["out"]["key"]]
        paths = [[r] for r in recs]
        for p in paths:
            w.acts(p, who); paths += [p + [r] for r in recs if len(p) < 4 and r not in p and r["out"]["signer"] == dig(p[-1]["out"]["com"])]
    def fit(w, com): return sum(k in w.bad for k in com[2]) <= com[0]
    def lost(w, key):
        """No stored output of the key signs beside silent cheaters, and none that is made anew from a stored blank output, after honest operators share all and list each fit committee that they may. On a chain only the installed output signs (B7)."""
        w.entries(); recs = w.share(); [o.list(number=k) for o in w.who() for k, (c, _) in o.L["table"].items() if w.fit(c)]; w.boot()
        for r in itertools.chain(recs, w.reopen(recs)):
            if r["out"]["key"] == key and w.live in (None, hsh(r["out"])):
                s = w.sign(r, b"last", silent=True, tag=99)
                if s and w.n.verify(key, b"last", s): return False
        return True
    def reopen(w, recs):
        """Resharings from each blank output to each fit committee, beside silent cheaters. A chain has none once an output is installed."""
        coms = {dig(c): c for o in w.who() for c, _ in o.L["table"].values() if w.fit(c)}
        for b, d in itertools.product([r for r in recs if not r["out"]["key"] and w.live is None], coms):
            t = task("reshare", hsh(b["out"]), d, 98); [o.approve(t=t) for o in w.who()]; e = w.session(t, b["out"]["com"], coms[d], b, silent=True); new = e.ok and e.give(w.boot(None, False)); e.close()
            if new: w.tell(new); yield new
    def late(w, *numbers):
        """The adversary reads each machine that holds or held a disk of these committees. True if its view then fixes the key."""
        [m.late() for o in w.who() for vk, m in o.machines.items() if any((vk[0] if isinstance(vk, tuple) else vk) in w.com[k][2] for k in numbers)]; return w.n.fixes() > 0
    def sks(w, k, who=""):
        """The identity keys of the corrupt positions of committee k, and those read from the named operators."""
        return {p: w.bad[vk]["sk"] if vk in w.bad else o.machines[vk].drawn["sk"] for p, vk in enumerate(w.com[k][2], 1) for o in [next((o for o in w.who(who) if vk in o.machines), None)] if vk in w.bad or o}
    def fake(w, signer, k, key, sks, op=None, ent={}, like=None):
        """An output that no session built: noise under each position, but for the entries given."""
        n, op = w.n, op or dict(task=task("reshare", w.n.rng.bytes(32), dig(w.com[k])), number=0, lives=()); sid = sid_of(w.ns, op); names, e = (w.ns, sid, dig(w.com[signer]), dig(w.com[k])), []
        for p, vk in enumerate(w.com[k][2], 1):
            v, r = Lin(int(n.rng.integers(1, PRIME))), n.rng.bytes(32); c = commit(key is None, v, r)
            e.append(like["out"]["ent"][p - 1] if like else (c, 1, v, r) if ent.get(p) == "shown" else (c, 0, *n.seal(w.bad[vk]["seed"], names, p, v, r)) if vk in w.bad else (c, 0, n.rng.bytes(32), v, r))
        out = dict(ns=w.ns, sid=sid, signer=names[2], com=w.com[k], key=key, ent=tuple(e))
        return dict(out=out, cert=tuple((p, n.sign(sk, "endorse", w.ns, sid, p, hsh(out))) for p, sk in sks.items()), signer=w.com[signer], op=op)

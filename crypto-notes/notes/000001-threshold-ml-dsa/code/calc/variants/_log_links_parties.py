"""Parties of log_links_inputs.py: carriers by Tables A to C of proofs/gyre-async-links.md, a small library, and places of majority Moulin.

The steps, their order and their tests run as code on messages. Hashes, signatures and the KEM are ideal. As in ML-KEM, a receiver learns the coins of a ciphertext.
Two weaker KEMs serve some plays. With weak = w one ciphertext in w shows its secret. A ciphertext changed by maul decapsulates to a public function of one bit of the secret.
Counts have 4 bits, a length counts the body alone, a record comes whole, and side links use rule 6. A process also stands for a voter that holds its key, at the listening end of a side link.
The library tests R4 and takes each name once. A dial takes each session as read, and a place takes each list as admitted.
Two switches serve controls. With joined the PRF of a place reads its parts as one string. With strict only a record whose tag passes starts a wait again.
"""
import copy

from _inputs_kit import *

CAP, WRAP = 64, 16  # the largest frame, and the end of the count


class Links(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.weak, n.mauled, n.tape, n.made, n.cards, n.capsules, n.joined, n.strict = 0, {}, [], set(), [], [], False, False

    def on(n, rule): n.met.add(rule); return rule not in n.drop
    def only(n, rule, x): return x if n.on(rule) else None

    def HL(n, use, secrets, *public, size=32):
        secrets = tuple(x for x in secrets if x is not None); out = flow(size, "L", use, secrets, public); n.rule(secrets, out); return out

    def keygen(n, seed): dk = n.F(seed, "dk"); ek = flow(32, "kem", dk); n.sks[ek] = dk; return ek, dk

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        if ek in n.sks: n.rule((n.sks[ek], ct), coins)
        if n.weak and ct[0] % n.weak == 0: n.tell(ss)
        return n.show(ct), ss

    def maul(n, ct, t): c = flow(32, "maul", ct, t); n.mauled[c] = (ct, t); return c
    def bit(n, t, b): return flow(32, "probe", t, b)

    def decaps(n, dk, ct):
        old, t = n.mauled.get(ct, (None, 0)); ss = n.kem.get((flow(32, "kem", dk), old))
        return n.bit(t, ss[t // 8] >> t % 8 & 1) if ss else super().decaps(dk, ct)

    def secret(n, ek, ct):
        """The secret of a ciphertext if the view gives it, and else a guess."""
        ss = n.kem.get((ek, ct)); return ss if ss in n.close() else n.rng.bytes(32)

    def string(n, names, ct, K, nl, nh, ek2=None, ct2=None, K2=None):
        K = n.only("K in the full string" if K2 else "K in the string", K)
        return ((K, n.only("fresh secret in the string", K2)), (n.only("names in the string", names), n.only("ct in the string", ct), n.only("dialer nonce", nl), n.only("listener nonce", nh), n.only("fresh key in the string", ek2), n.only("fresh ct in the string", ct2)))

    def where(n, use, way, k, head): return n.only("direction in " + use, way), n.only("count in " + use, k % WRAP), n.only("head in " + use, head)
    def tag(n, S, way, k, head, x): return n.HL("tag", S[0], S[1], n.where("tag", way, k, head), x)
    def pad(n, S, way, k, head, tag, size): return n.HL("pad", S[0], S[1], n.where("pad", way, k, head), n.only("pad reads tag", tag), size=size)

    def seal(n, S, way, k, head, x):
        tag = n.tag(S, way, k, head, x); pad = n.pad(S, way, k, head, tag, len(x)); rec = dict(head=head, tag=tag, body=xor(x, pad), k=k)
        n.tape.append((pad, rec)); return rec

    def read(n):
        """Heads and bodies of all recorded records whose pad the view gives."""
        known = n.close(); return [(r["head"], xor(r["body"], p)) for p, r in n.tape if p and p in known]

    def card(n, names, ek): return "card", names[:2], n.only("card names receiver", names[2]), n.only("card covers key", ek)
    def capsule(n, names, ek, ct): return "capsule", names[0], n.only("capsule names low end", names[1]), names[2], n.only("capsule covers key", ek), n.only("capsule covers ct", ct)


ident = lambda vk: H("party", vk)
joined = lambda *x: b"".join(y if isinstance(y, bytes) else repr(plain(y)).encode() for y in x)
def disk(n, form, name=b"launch"): sk, vk = n.pair("sig"); return dict(sk=sk, vk=vk, seed=n.rng.bytes(64), form=form, ns=H("ns", form, name))
def machine(n): return dict(key=n.rng.bytes(64), store=[])


def conn(*fields):
    """A step on a connection. A refusal ends it."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **m):
            try: return f(s, **m)
            except Refused:
                if s.keeps("refusal ends"): s.end(m["c"])
                raise
        return step("c", *fields)(run)
    return mark


class Process(Party):
    def __init__(s, n, d, m=None, corrupt=False, build=0):
        super().__init__(n, d["vk"][:2].hex() + "*" * corrupt, corrupt)
        s.sk, s.vk, s.ns, s.form, s.id, s.m, s.build, s.fault, s.open_source = d["sk"], d["vk"], d["ns"], d["form"], ident(d["vk"]), m or machine(n), build, False, False
        s.ls = n.HL("link-seed", (d["seed"] if n.on("seed from disk") else s.m["key"],), s.ns, s.id, size=64)
        s.tasks, s.kept, s.own, s.conns, s.live, s.side, s.owed, s.left = [], {}, {}, {}, {}, {}, [], []
        s.sessions, s.taken, s.handed, s.entries, s.parts = {}, {}, [], [], {}
        if corrupt: n.tell(d["seed"], d["sk"], s.m["key"])

    def copy(s): return copy.deepcopy(s, {id(s.net): s.net})
    def memory(s): return [s.ls, s.kept, s.own, s.conns, s.owed, s.left, s.taken]
    def draw(s):
        x = s.fresh(64)
        if s.open_source: s.net.tell(x)
        return x
    def at(s, c, *states):
        if s.conns.get(c, {}).get("st") not in states: raise Refused("order")
        return s.conns[c]

    # Table A
    @step("committee", "target")
    def approve(s, committee, target): s.tasks.append(committee + target); return True
    @step()
    def withdraw(s): s.tasks = []; return True
    def listed(s, pid): return next((v for t in s.tasks if s.vk in t for v in t if ident(v) == pid), None)
    def peer(s, pid, key):
        s.need(not_own=pid != s.id)
        vk = s.kept[pid]["vk"] if pid in s.kept else s.listed(pid)
        if key and vk and not s.keeps("key from record"): vk = key
        if not vk and key and ident(key) == pid and not s.keeps("listed peer"): vk = key
        if not vk: raise Refused("listed peer")
        return vk
    def lower(s, vk): return s.vk < vk if s.net.on("order of keys") or not s.build else s.vk[::-1] < vk[::-1]
    def keep(s, pid, **x):
        s.kept[pid] = x
        if not s.keeps("memory only"): s.m["store"].append(x["K"])
    def twice(s, make):
        x, y = make(), make()
        if s.fault: s.fault, x = False, (xor(x[0], b"\1" + bytes(31)), x[1])
        s.need(twice=x == y); return x
    def hedged(s, use, rule, nonce, names, *shake):
        x = s.draw() if s.net.on(rule) else nonce
        if not s.keeps("erase fresh bytes"): s.left.append(x)
        return s.net.HL(use, (s.net.only("seed in fresh part", s.ls), x), names, s.net.only("handshake in " + use, shake))

    # Table B
    @conn("pid", "session")
    def dial(s, c, pid, session):
        n, both = s.net, session["committee"] + session["target"]; told = next((v for v in both if ident(v) == pid), None)
        vk = s.peer(pid, told); s.need(ends=s.lower(vk), session_names_both=s.vk in both and vk in both, one_dial=all(x["pid"] != pid or x.get("aside") for x in s.conns.values()))
        names, nl = (s.ns, s.id, pid), n.show(s.draw()); s.conns[c] = dict(st="dial", pid=pid, vk=vk, names=names, nl=nl, card=pid not in s.kept, way=0)
        out = dict(frm=s.id, nonce=nl, key=s.vk, form=s.form)
        if pid not in s.kept and (pid not in s.own or not s.keeps("keep the first")):
            s.need(approval_at_the_card=s.listed(pid))
            seed = n.HL("key", (s.ls if n.on("key from seed") else s.own.setdefault("fresh", s.draw()),), names[:2], n.only("key for each peer", pid))
            ek, dk = s.twice(lambda: n.keygen(seed)); s.own[pid] = dict(ek=ek, dk=dk, sig=n.sign(s.sk, *n.card(names, ek)))
            if not s.corrupt: n.cards.append((s.id, pid))
        return out if pid in s.kept else out | dict(card=s.card(pid))
    def card(s, pid): return dict(ek=s.own[pid]["ek"], sig=s.own[pid]["sig"])

    @conn("frm", "nonce", "card?", "key?", "form?")
    def answer(s, c, frm, nonce, card=None, key=None, form=None):
        if c in s.conns: raise Refused("order")
        vk = s.peer(frm, key); s.need(ends=not s.lower(vk), nonce_length=len(nonce) == 64)
        s.conns[c] = dict(st="card", pid=frm, vk=vk, names=(s.ns, frm, s.id), nl=nonce, card=card is not None, way=1, form=s.form if s.keeps("form from ns") else form or s.form)
        return dict(lacking=True) if card is None and frm not in s.kept else s.reply(c, card)
    @conn("lacking")
    def lacking(s, c, lacking):
        x = s.at(c, "dial")
        if x["card"] or x.get("asked"): raise Refused("order")
        x["asked"] = True; return dict(card=s.card(x["pid"]))
    @conn("card")
    def take_card(s, c, card): s.at(c, "card"); return s.reply(c, card)

    def reply(s, c, card):
        n, x = s.net, s.conns[c]; pid, names = x["pid"], x["names"]
        if card and (pid not in s.kept or not s.keeps("keep the first")):
            ek = card["ek"]
            s.need(approval_at_the_capsule=s.listed(pid), form_of_key=len(ek) == 32, card_signature=n.valid(x["vk"], card["sig"], *n.card(names, ek)))
            coins = n.HL("coin", (s.ls if n.on("coins from seed") else s.draw(),), n.only("names in coins", names), n.only("key in coins", ek))
            ct, K = s.twice(lambda: n.encaps(ek, coins)); s.keep(pid, vk=x["vk"], ct=ct, K=K, sig=n.sign(s.sk, *n.capsule(names, ek, ct)))
            if not s.corrupt: n.capsules.append((s.id, pid))
        k, nh = s.kept[pid], n.show(s.draw()); out = dict(nonce=nh); x.update(st="sent", nh=nh, ek2=None, sent=0, got=0)
        if x["card"]: out["capsule"] = dict(ct=k["ct"], sig=k["sig"])
        if x["form"] == "mixed": x["ek2"], x["dk2"] = n.keygen(s.hedged("fresh-key", "own draw for the key", nh, names, k["ct"], x["nl"], nh)); out["ek2"] = x["ek2"]
        x["S"] = n.string(names, k["ct"], k["K"], x["nl"], nh, x["ek2"]); out["rec"] = s.out(x, (), b"")
        if not s.keeps("replace at open"): s.replace(c)
        if not s.keeps("listener waits"): out["early"] = s.resend(x)
        return out

    @conn("nonce", "rec", "capsule?", "ek2?", "early?")
    def take_answer(s, c, nonce, rec, capsule=None, ek2=None, early=None):
        n, x = s.net, s.at(c, "dial"); pid, names = x["pid"], x["names"]
        if x["card"] and capsule is None or s.keeps("form from ns") and (s.form == "mixed") != (ek2 is not None): raise Refused("fields")
        if capsule and (pid not in s.kept or not s.keeps("keep the first")):
            ct, own = capsule["ct"], s.own[pid]
            s.need(length_of_ct=len(ct) == 32, capsule_signature=n.valid(x["vk"], capsule["sig"], *n.capsule(names, own["ek"], ct)))
            s.keep(pid, vk=x["vk"], ct=ct, K=n.decaps(own["dk"], ct))
        k = s.kept[pid]; s.need(nonce_length=len(nonce) == 64); x.update(S=n.string(names, k["ct"], k["K"], x["nl"], nonce, ek2), sent=0, got=0); out = {}
        s.zero(x, rec, "record 0 at the dialer")
        if ek2 is not None:
            s.need(form_of_fresh_key=len(ek2) == 32)
            out["ct2"], K2 = n.encaps(ek2, s.hedged("fresh-coin", "own draw for the coins", x["nl"], names, k["ct"], x["nl"], nonce, ek2))
            x["S"] = n.string(names, k["ct"], k["K"], x["nl"], nonce, ek2, out["ct2"], K2)
        out["rec"] = s.out(x, (), b""); return out | dict(more=s.open(c))

    @conn("rec", "ct2?")
    def take_zero(s, c, rec, ct2=None):
        n, x = s.net, s.at(c, "sent", "open"); k = s.kept[x["pid"]]
        if not x["way"]: raise Refused("order")
        s.need(record_0_once=x["st"] == "sent")
        if (x["ek2"] is None) != (ct2 is None): raise Refused("fields")
        if ct2 is not None:
            s.need(length_of_fresh_ct=len(ct2) == 32)
            if "dk2" not in x: raise Refused("one decapsulation")
            K2 = n.decaps(x.pop("dk2") if s.keeps("one decapsulation") else x["dk2"], ct2); x["S"] = n.string(x["names"], k["ct"], k["K"], x["nl"], x["nh"], x["ek2"], ct2, K2)
        s.zero(x, rec, "record 0 at the listener"); return dict(more=s.open(c))

    def passes(s, x, rec, k):
        n, way = s.net, 1 - x["way"]; body = xor(rec["body"], n.pad(x["S"], way, k, rec["head"], rec["tag"], len(rec["body"])))
        x["body"] = body; return n.tag(x["S"], way, k, rec["head"], body) == rec["tag"]
    def zero(s, x, rec, rule):
        s.need(empty_record=rec["head"] == () and rec["body"] == b"")
        if s.keeps(rule) and not s.passes(x, rec, 0): raise Refused(rule)
        x["got"] += 1
    def replace(s, c):
        old = s.live.get(s.conns[c]["pid"])
        if old not in (None, c): s.end(old)
        s.live[s.conns[c]["pid"]] = c
    def open(s, c): s.replace(c); s.conns[c]["st"] = "open"; return s.resend(s.conns[c])

    # Table C
    def out(s, x, head, body):
        s.need(count_ends=x["sent"] < WRAP); x["sent"] += 1; x.setdefault("sids", set()).update(head[2][:1] if head[2:] else ())
        return s.net.seal(x["S"], x["way"], x["sent"] - 1, head, body)
    def records(s, x, m):
        head, body = (m["cls"], len(m["body"])) + ((m["name"],) if m["cls"] != 2 else ()), m["body"]
        return [s.out(x, head, body)] if s.net.on("whole message") else [s.out(x, head, body[:len(body) // 2]), s.out(x, head, body[len(body) // 2:])]
    def resend(s, x): return [r for to, m in s.owed if ident(to) == x["pid"] for r in s.records(x, m)]

    @step("to", "cls", "name", "body")
    def send(s, to, cls, name, body):
        """The library hands over a message. It gives the connection and the records, or nothing while no link is live."""
        m, pid = dict(cls=cls, name=name, body=body), ident(to); s.owed.append((to, m))
        if not s.corrupt: s.net.made.add((s.vk, to, name, body))
        c = s.live.get(pid) if s.keeps("frames leave on no side link") else s.side.get(pid, s.live.get(pid))
        try: return (c, s.records(s.conns[c], m)) if c else (None, [])
        except Refused: s.end(c); raise

    @conn("head", "tag", "body", "k?")
    def take(s, c, head, tag, body, k=None):
        x = s.at(c, "open"); x["came"] = x.get("came") or not s.net.strict; k = x["got"] if s.keeps("own count") else k; early = not s.keeps("tag before library")
        if early and head[0] == 1 and head[1] > CAP: s.frame(sender=x["vk"], name=head[2], body=None)
        s.need(head_form=head[0] in (1, 2) and (head[0] == 2 or head[1] <= CAP) and (len(body) == head[1] or len(body) < head[1] and not s.net.on("whole message")), count_ends=x["got"] < WRAP)
        ok = s.passes(x, dict(head=head, tag=tag, body=body), k)
        if early and head[0] == 1: s.frame(sender=x["vk"], name=head[2], body=x["body"])
        s.need(tag=ok); body = x.pop("body"); x["got"] += 1; x["came"] = True
        if not s.net.on("whole message") and len(body) < head[1]:
            body = s.parts.pop(c, b"") + body
            if len(body) < head[1]: s.parts[c] = body; return True
        if head[0] == 2: s.entries.append((x["vk"], body)); return True
        s.need(side_link_takes_class_2=not x.get("aside")); x.setdefault("sids", set()).add(head[2][0])
        s.handed.append((c, head, body)); named = s.sessions.get(head[2][0], {}).get("committee", ())
        done = s.frame(sender=x["vk"] if s.keeps("sender from link") or head[2][2] >= len(named) else named[head[2][2]], name=head[2], body=body)
        if not done and not s.net.on("library ends no link"): s.end(c)
        return True

    def end(s, c):
        x = s.conns.pop(c, None); s.parts.pop(c, None)
        for d in (s.live, s.side):
            if x and d.get(x["pid"]) == c: del d[x["pid"]]
        if x and not s.keeps("erase at the end"): s.left.append(x)
    @step("c")
    def closed(s, c): s.end(c); return True
    @step("c")
    def wait(s, c):
        """A wait has passed on an open link. Each whole record that came starts it again, whatever its tests gave."""
        if not s.at(c, "open").pop("came", False) and s.keeps("a wait ends a link"): s.end(c)
        return True
    @step("sid")
    def erase(s, sid):
        s.sessions.pop(sid); s.taken = {k: v for k, v in s.taken.items() if k[0] != sid}; s.handed = []
        if s.keeps("drop what is owed"): s.owed = [(to, m) for to, m in s.owed if m["name"][0] != sid]
        if s.form == "mixed" and s.keeps("erasure ends links"): [s.end(c) for c, x in list(s.conns.items()) if sid in x.get("sids", ())]
        return True

    # The library: a name is (sid, type, sender's position, receiver's position)
    @step("sid", "committee")
    def join(s, sid, committee): s.sessions[sid] = dict(committee=committee); return True
    @step("sender", "name", "body")
    def frame(s, sender, name, body):
        com = s.sessions.get(name[0], {}).get("committee", ())
        if max(name[2:]) >= len(com) or min(name[2:]) < 0 or name in s.taken: raise Refused("name")
        s.need(R4=com[name[2]] == sender != s.vk == com[name[3]]); s.taken[name] = (com[name[2]], body); return True

    # Side links, by items 1 and 2, with coins from the link seed
    def coin(s, role, names, *shake): return s.net.HL("side-coin", (s.ls,) + ((s.draw(),) if s.net.on("inputs of side coins") else ()), role, s.net.only("inputs of side coins", (names, shake)))
    @conn("to")
    def side_dial(s, c, to): s.conns[c] = dict(st="s1", pid=ident(to), vk=to, nl=s.draw(), aside=True, way=0, sent=1, got=1); return dict(key=s.vk, nonce=s.conns[c]["nl"])
    @conn("key", "nonce")
    def side_answer(s, c, key, nonce):
        ek, dk = s.net.keygen(s.coin("holder", (key, s.vk), nonce)); s.conns[c] = dict(st="s2", pid=ident(key), vk=key, ek=ek, dk=dk, aside=True, way=1, sent=1, got=1)
        return dict(ek=ek, sig=s.net.sign(s.sk, "handshake", s.ns, ek, key, nonce))
    @conn("ek", "sig")
    def side_take(s, c, ek, sig):
        n, x = s.net, s.at(c, "s1")
        if not n.valid(x["vk"], sig, "handshake", s.ns, ek, s.vk, x["nl"]): raise Refused("item 1")
        ct, K = n.encaps(ek, s.coin("dialer", (s.vk, x["vk"]), x["nl"], ek)); x.update(st="open", S=((K,), (ek, ct))); s.side[x["pid"]] = c
        return dict(ct=ct, sig=n.sign(s.sk, "handshake", s.ns, ek, ct, x["vk"]))
    @conn("ct", "sig")
    def side_end(s, c, ct, sig):
        n, x = s.net, s.at(c, "s2")
        if not n.valid(x["vk"], sig, "handshake", s.ns, x["ek"], ct, s.vk): raise Refused("item 1")
        x.update(st="open", S=((n.decaps(x.pop("dk"), ct),), (x["ek"], ct))); s.side[x["pid"]] = c; return True
    @step("to", "body")
    def side_send(s, to, body): s.net.made.add((s.vk, to, None, body)); c = s.side[ident(to)]; return c, s.records(s.conns[c], dict(cls=2, body=body))


class Place(Party):
    """A place of majority Moulin whose kept encapsulations take their coins from its hedge. A line holds a KEM key, a link key and a name, and host is what a machine shares among its places.
    Builds 0 and 1 differ in the hash of a half and in the bytes of a cell. The link of a request or an answer is a signature under the link key of the sender's line, on both ends.
    A request comes with a number that must rise, and a cell goes to the line of the own list that shows the KEM key of the asker (Table B of proofs/adaptive-moulin-majority-ahead.md)."""

    def __init__(s, n, host=None, corrupt=False):
        super().__init__(n, "place" + "*" * corrupt, corrupt); s.host = host if host is not None else {}
        s.dk, s.ek = n.pair("kem"); s.sk, s.vk = n.pair("sig"); s.hedge = n.rng.bytes(64) if n.on("hedge for one place") else s.host.setdefault("hedge", n.rng.bytes(64))
        s.line, s.build, s.check, s.num, s.seen, s.fault = (s.ek, s.vk, s.host.setdefault("name", n.rng.bytes(8))), 0, H("check", s.hedge, s.dk, s.sk), 0, {}, False
        s.claims = set() if n.on("claims for the asker") else s.host.setdefault("claims", set()); s.restart()
        if corrupt: s.read()
    def read(s): s.net.tell(s.dk, s.sk, s.hedge)
    def falls(s): s.read(); s.corrupt, s.name = True, "place*"
    def seat(s, lst, cells=None): s.lst, s.idx, s.cells, s.row = lst, lst.index(s.line), cells, cells is not None
    @step("build?", "agreed?")
    def restart(s, build=0, agreed=0):
        """agreed is the build on which the operators of all running places agree now. A place whose start is refused stays down."""
        s.mem, s.leaves, s.asked, s.paced, s.up = {}, {}, {}, set(), False
        s.need(one_build=build == agreed, check_value=s.check == H("check", s.hedge, s.dk, s.sk)); s.build, s.up = build, True; return True
    def prf(s, label, *x): return s.net.HL("draw" if label == "nonce" or not s.net.on("label of its own") else label, (s.hedge,), *([joined(*x)] if s.net.joined else x))
    def capsule(s, lst, j):
        n, ek = s.net, lst[j][0]
        if not s.up: raise Refused("down")
        if (lst, j) not in s.mem: s.mem[lst, j] = s.prf("kept", n.only("release in coins", s.build), n.only("sender in coins", (s.lst, s.idx)), n.only("receiver in coins", (lst, j)), n.only("receiver key in coins", ek)) if n.on("coins from hedge") else s.fresh()
        return (s.mem[lst, j],) + n.encaps(ek, s.mem[lst, j])
    def half(s, ss, inv, nc, ct, build): return H(s.net.F(ss, "half", inv, nc, ct), build)

    @step("inv", "lst", "source?")
    def round0(s, inv, lst, source=None):
        nc, out = s.net.show(s.prf("nonce", source or s.fresh())), {}
        for j in range(len(lst)):
            if (lst, j) != (s.lst, s.idx): _, ct, ss = s.capsule(lst, j); out[j] = s.leaves[inv, j] = (ct, s.half(ss, inv, nc, ct, s.build), nc, lst)
        return out
    @step("inv", "leaf")
    def round1(s, inv, leaf):
        ct, h, nc, _ = leaf
        if not s.up: raise Refused("down")
        return "good" if s.half(s.net.decaps(s.dk, ct), inv, nc, ct, s.build) == h and not s.fault else s.net.sign(s.sk, "dispute", inv, leaf, s.idx)
    @step("inv", "j", "sig")
    def dispute(s, inv, j, sig):
        leaf = s.leaves[inv, j]; s.need(dispute_signature=s.net.valid(leaf[3][j][1], sig, "dispute", inv, leaf, j)); return s.net.show(s.capsule(leaf[3], j)[0])
    @step("inv")
    def disclose(s, inv): s.need(no_request_for_coins=False); return s.net.show([s.capsule(x[3], j)[0] for (i, j), x in s.leaves.items() if i == inv])
    @step("inv", "j", "leaf", "point")
    def deal(s, inv, j, leaf, point):
        """A point for new party j, under the run key, which joins the own half and the half in the leaf of j."""
        n, (ct, _, nc, lst), (ct2, _, nc2, _) = s.net, s.leaves[inv, j], leaf
        pad = n.HL("run", (n.F(s.capsule(lst, j)[2], "half", inv, nc, ct), n.F(n.decaps(s.dk, ct2), "half", inv, nc2, ct2)), inv, size=len(point)); n.tape.append((pad, dict(head=("deal", j), body=xor(point, pad)))); return xor(point, pad)
    @step("lst", "j")
    def request(s, lst, j):
        _, ct, ss = s.capsule(lst, j); r, frm = (ct, s.net.show(s.fresh())), (s.lst, s.idx); s.asked[r] = (lst, j, ss); s.num += 1
        return dict(req=r, frm=frm, num=s.num, sig=s.net.sign(s.sk, "request", frm, (lst, j), s.num, r))
    @step("req", "frm", "num", "sig", "tick?")
    def serve(s, req, frm, num, sig, tick=None):
        """With a tick, each place that asks gets one answer in it."""
        n, (to, vk, name), me, out = s.net, frm[0][frm[1]], (s.lst, s.idx), dict(claim=s.row)
        if not n.valid(vk, sig, "request", frm, me, num, req) or num <= s.seen.get(frm, 0): raise Refused("link of a request")
        s.seen[frm] = num
        if tick is not None:
            who, paced = (frm if n.on("pace by place") else name, tick), s.paced if n.on("pace by pair") else s.host.setdefault("paced", set())
            if who in paced: raise Refused("pace")
            paced.add(who)
        u = next((i for i, x in enumerate(s.lst) if x[0] == to and i != s.idx), None)
        if s.cells and u is not None: _, c, ss = s.capsule(s.lst, u); pad = n.F(ss, "cell", req, s.ek, c, size=33); out.update(ct=c, cell=xor(b"\1" + s.cells[u] if s.build else s.cells[u] + b"\0", pad)); n.tape.append((pad, dict(head=(s.idx, u), body=out["cell"])))
        tag = n.F(n.decaps(s.dk, req[0]), "tag", req, to, out); return dict(req=req, ans=out, tag=tag, sig=n.sign(s.sk, "answer", me, frm, req, out, tag))
    @step("req", "ans", "tag", "sig")
    def take(s, req, ans, tag, sig):
        lst, j, ss = s.asked[req]; s.need(link_of_an_answer=s.net.valid(lst[j][1], sig, "answer", (lst, j), (s.lst, s.idx), req, ans, tag))
        del s.asked[req]; s.need(answer_tag=tag == s.net.F(ss, "tag", req, s.ek, ans))
        if ans["claim"]: s.claims.add((lst, j))
        return s.look()
    @step()
    def look(s):
        """Three claims from another list, which stands for a later one, let a place erase its row."""
        if any(sum(l == x for l, _ in s.claims) >= 3 for x, _ in s.claims if x != s.lst): s.row = False
        return True

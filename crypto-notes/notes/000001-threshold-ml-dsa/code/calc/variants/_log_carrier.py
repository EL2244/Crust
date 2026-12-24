"""The carrier of proofs/gyre-async.md, Tables A and B. Used by log_carrier_inputs.py."""
from _log_carrier_lib import *

WRAP, CHUNK = 64, 24
TYPES = dict(process=(20, 32, 33, 4), sequencer=(21, 26), client=(29, 4), voter=(1, 2, 3, 4))


class Carrier(Party, Library):
    """One process, sequencer, voter or client. form holds: renew ("session" or "ratchet"), admit, confirm, bundle."""

    def __init__(s, net, role, disk, ns, form, seqs=(), approved=(), corrupt=False, known=False):
        super().__init__(net, role, corrupt)
        s.role, s.sk, s.vk, s.ns, s.form, s.seqs, s.approved, s.known = role, *disk, ns, form, tuple(seqs), list(approved), known
        s.conn, s.live, s.q, s.barred, s.medium, s.litter, s.bag, s.fetches, s.parties, s.opened, s.closed = {}, {}, [], set(), [], [], [], {}, (), set(), set()
        s.start()
        s.chain = not seqs
        s.form = form | dict(confirm=form["confirm"] or form["renew"] == "ratchet" and s.forms("ratchet confirms"))
        s.patience, s.grown, s.time, s.clock, s.stepped, s.later = {}, {}, 0, 0, -1, []
        sig = net.sign(s.sk, "secret" if s.forms("secret context") else "admit", b"fixed")
        net.rule((s.sk,), sig)
        s.keeps("secret hidden") or net.tell(sig)
        s.secret = net.F(sig, "lasting")
        corrupt and net.tell(s.sk)

    def forms(s, rule): return s.net.met.add(rule) or rule not in s.net.drop
    keeps = forms      # a cheater's carrier works as an honest one but makes no test, and plays add its lies

    def need(s, **tests): s.corrupt or super().need(**tests)
    def ctx(s, kind): return kind if s.forms("kind context") else "link"

    def coin(s, C, label, *seen):
        x = s.fresh()
        s.known and s.net.tell(x)
        out = s.net.both(s.secret, x, label, s.vk, C["peer"], C["kind"], C["extra"], seen)
        C["draws"] += [x, out]
        return out

    def text(s, C, label, *x):
        E, H = (s.vk, C["peer"]) if C["E"] else (C["peer"], s.vk)
        extra = C["extra"] if C["kind"] == "frame" or s.forms("role signed") else b""
        return (bytes([label]) if s.forms("labels") else b"") + b"".join(x) + extra + C["nonce"] + (s.ns if s.forms("ns signed") else b"") + E + (H if label == 2 else b"")

    def pass_text(s, C, ch, own):
        E, H = (s.vk, C["peer"]) if C["E"] else (C["peer"], s.vk)
        return ("admit" if s.forms("admit context") else s.ctx(C["kind"])), ch + (own if s.forms("own bytes signed") else b"") + (s.ns if s.forms("admit ns") else b"") + (E if s.forms("dialer signed") else b"") + (H if s.forms("dialed signed") else b"")

    def file(s, C): return C["peer"], C["kind"], C["extra"] if C["kind"] == "frame" or s.keeps("role") else b"", C["kind"] == "side" and s.keeps("side by end") and C["E"]
    def at(s, c, stage):
        if s.conn.get(c, {}).get("stage") != stage:
            raise Refused("order")
        return s.conn[c]

    def fail(s, c, **tests):
        """A refusal ends the connection with its dial or link."""
        try:
            s.need(**tests)
        except Refused:
            s.end(c)
            raise

    def may_sign(s, c): s.fail(c, process_signs=s.conn[c]["kind"] != "frame" or s.role == "process")

    def mine(s, sid, peer, end):
        S = s.ses.get(sid)
        if S is None or not s.names(S, peer) or not s.names(S, s.vk):
            raise Refused("session")
        s.need(**{"open_at_" + end: S["open"], "erased_at_" + end: sid not in s.gone, "own_life_at_" + end: s.member(S) or s.vk in S["target"]})

    @step("c", "peer", "kind", "sid")
    def dial(s, c, peer, kind, sid):
        """For frames, sid names the session that the dial rests on. For a side link the key is a word of the operator."""
        extra = bytes([1 if s.role == "process" else 2])
        if kind == "frame":
            s.mine(sid, peer, "E")
            s.need(lower_dials=s.vk < peer)
            extra = sid if s.form["renew"] == "session" else b""
        C = dict(E=True, peer=peer, kind=kind, extra=extra, stage="dial", draws=[])
        if s.file(C) in s.live or any(D["E"] and s.file(D) == s.file(C) for D in s.conn.values()):
            raise Refused("one dial")
        s.conn[c] = C
        if not s.keeps("own bytes last"):
            C["own"] = s.fresh()
            return dict(frm=s.vk, kind=kind, extra=extra, own=C["own"])
        return dict(frm=s.vk, kind=kind, extra=extra)

    @step("c", "frm", "kind", "extra", "form?", "own?")
    def take_dial(s, c, frm, kind, extra, form=None, own=None):
        if c in s.conn or kind not in ("frame", "side") or len(frm) != 32 or frm in s.barred:
            raise Refused("dial")
        s.need(dial_kind=(kind == "frame") == (s.role == "process") and s.role != "client")
        if kind == "frame" and s.role == "process":
            s.need(peer_picked=any(frm in com for com in s.approved), peer_lower=frm < s.vk)
            if len(extra) != (8 if s.form["renew"] == "session" else 0):
                raise Refused("extra")
            extra and s.mine(extra, frm, "H")
        elif kind == "side" and extra not in (b"\1", b"\2"):
            raise Refused("extra")
        C = s.conn[c] = dict(E=False, peer=frm, kind=kind, extra=extra, stage="nonce", draws=[], weak=form == "weak" and not s.keeps("form fixed"))
        C["admit"] = s.form["admit"] and (form != "open" or s.keeps("form fixed"))
        if not s.keeps("open ends") and s.file(C) in s.live:
            s.end(s.live[s.file(C)])
        if C["admit"]:
            C["ch"] = s.fresh() if s.keeps("challenge fresh") else flow(32, s.secret)
        return dict(ch=C.get("ch"))

    @step("c", "ch")
    def greet(s, c, ch):
        C = s.at(c, "dial")
        if (ch is not None) != s.form["admit"]:
            s.end(c)
            raise Refused("form")
        C["stage"], C["nonce"] = "key", s.coin(C, "nonce")
        if ch is None:
            return dict(nonce=C["nonce"])
        s.fail(c, challenge_length=len(ch) == 32)
        own = C.get("own") or s.fresh()
        return dict(nonce=C["nonce"], own=own, sig=s.net.sign(s.sk, *s.pass_text(C, ch, own)))

    @step("c", "nonce", "own?", "sig?")
    def offer(s, c, nonce, own=None, sig=None):
        C = s.at(c, "nonce")
        if C["admit"]:
            good = isinstance(own, bytes) and len(own) == 32 and s.net.valid(C["peer"], sig, *s.pass_text(C, C["ch"], own))
            good or s.keeps("failure free") or s.barred.add(C["peer"])
            s.fail(c, admit_signed=good)
            C["proved"] = not s.keeps("pass no proof")
        s.fail(c, one_length=len(nonce) == 32)
        s.may_sign(c)
        C["stage"], C["nonce"] = "capsule", nonce
        C["dk"] = s.coin(C, "key", nonce)
        C["ek"] = flow(32, "kem", C["dk"])
        s.net.sks[C["ek"]] = C["dk"]
        s.net.offers.append((s.vk, s.ns, C["peer"], c))
        return dict(ek=C["ek"], sig=s.net.sign(s.sk, s.ctx(C["kind"]), s.text(C, 1, C["ek"])))

    @step("c", "ek", "sig", "form?", "key?")
    def take_key(s, c, ek, sig, form=None, key=None):
        C = s.at(c, "key")
        key = C["peer"] if key is None or C["kind"] == "frame" or s.keeps("side key") else key
        s.fail(c, one_length=len(ek) == 32, key_signed=lambda: s.net.valid(key, sig, s.ctx(C["kind"]), s.text(C, 1, ek)))
        s.may_sign(c)
        ct, ss = s.net.encaps(ek, s.coin(C, "coin", C["nonce"], ek))
        C["weak"] = form == "weak" and not s.keeps("form fixed")
        out = dict(ct=ct, sig=s.net.sign(s.sk, s.ctx(C["kind"]), s.text(C, 2, ct, ek)))
        s.open(c, ss)
        return out

    @step("c", "ct", "sig")
    def take_capsule(s, c, ct, sig):
        C = s.at(c, "capsule")
        good = C.get("proved") or s.net.valid(C["peer"], sig, s.ctx(C["kind"]), s.text(C, 2, ct, C["ek"]))
        s.fail(c, one_length=len(ct) == 32, **{"capsule_signed" if C["kind"] == "frame" else "second_signature": good})
        s.open(c, s.net.decaps(C["dk"], ct))
        return True

    def keys(s, C, root):
        C.update(x=s.net.F(root, "export"), out=s.net.F(root, "key", C["E"]), inn=s.net.F(root, "key", not C["E"]))
        s.keeps("memory only") or s.medium.extend([C["x"], C["out"], C["inn"]])

    def open(s, c, ss):
        C = s.conn[c]
        if C["weak"]:      # a form with the classical exchange alone, which item 1 bars and this adversary breaks
            ss = flow(32, "classical", C["nonce"])
            s.net.tell(ss)
        s.file(C) in s.live and s.end(s.live[s.file(C)])
        s.keys(C, ss)
        if s.keeps("open erases"):
            C["draws"] = []
            C.pop("dk", None)
        else:
            C["draws"].append(ss)
        C.update(stage="open", sent=0, got=0, handed=0, quiet=0, part=None, chunks=b"", begun=None, items=[])
        s.live[s.file(C)] = c

    def secrets(s, C): return [C[k] for k in ("x", "out", "inn", "dk") if k in C] + C["draws"]

    def owed(s, it):
        ty = it["m"][5] if it["m"][0] == 2 else None
        if ty is None:
            return s.keeps("resend frames")
        last = [j for j in s.q if j["to"] == it["to"] and j["m"][0] == 2 and j["m"][5] == ty][-1] is it
        mine = [j for j in s.q if j["to"] == it["to"] and j["m"][0] == 2 and j["m"][5] == 20]
        shut = ty == 20 and it["m"][15] == CLOSE and s.opened <= s.closed and not any(j["m"][15] == OPEN for j in mine[mine.index(it):])      # the field is empty if no session is open
        return ty == 20 and it["sid"] not in s.closed and s.keeps("resend entries") or ty in (20, 33) and last and s.keeps("resend newest") or shut and s.keeps("resend closes")

    def end(s, c):
        C = s.conn.pop(c, None)
        if C is None:
            return
        if s.live.get(s.file(C)) == c:
            del s.live[s.file(C)]
        s.keeps("end erases") or s.litter.extend(s.secrets(C))
        part = C.get("part")
        if part and not s.keeps("tag first"):
            s.route(c, C, xor(part["text"], flow(len(part["text"]), "siv", C["inn"], part["tag"])), True)
        s.q = [it for it in s.q if it["only"] != c and (it["on"] != c or s.owed(it))]
        for it in s.q:
            it["on"] = None if it["on"] == c else it["on"]

    @step("c")
    def closed_by_network(s, c): s.end(c)

    def new_span(s):
        s.clock += 1
        if s.later:
            s.stepped, names, s.later = s.clock, s.later, []
            s.ratchet(names)

    def ratchet(s, sids):
        for c, C in list(s.conn.items()):
            if C["kind"] == "frame" and not C["extra"] and any(s.names(s.ses[x], C["peer"]) for x in sids):
                if C["stage"] == "open":
                    s.keeps("ratchet erases") or s.litter.extend(s.secrets(C))
                    s.keys(C, C["x"])
                    s.keeps("counts go on") or C.update(sent=0, got=0, handed=0)
                elif s.keeps("erase ends dials"):
                    s.end(c)

    def erase(s, sid, joined=True):
        for C in s.conn.values():
            B = C.get("begun")
            if B and B["sid"] == sid and not s.keeps("begun unchanged"):
                B["rest"] = bytes(len(B["rest"]))
        if s.keeps("erase drops"):
            s.q, s.bag = [it for it in s.q if it["sid"] != sid], [b for b in s.bag if b[1][5:13] != sid]
        for c, C in list(s.conn.items()) if s.keeps("erase acts") else ():
            if C["kind"] == "frame" and C["extra"] == sid:
                C["stage"] != "open" and not s.keeps("erase ends dials") or s.end(c)
        if not s.keeps("erase acts") or s.form["renew"] != "ratchet":
            return
        if joined or s.chain or s.stepped < s.clock or not s.keeps("gathered"):
            s.stepped = s.stepped if joined else s.clock
            s.ratchet([sid])
        else:
            s.later.append(sid)

    def lapse(s, sid):
        """L6: the process erases an open session and draws a new life."""
        s.gone.add(sid)
        s.taken = {k: v for k, v in s.taken.items() if k[:8] != sid}
        s.lives.append(s.net.rng.bytes(8))
        s.erase(sid)

    def hand(s, to, m, sid=None, role=1, on=None):
        """A message from the own library, or from Table B."""
        if m[0] == 1 and m[13] == ECHO and s.form["bundle"]:
            return s.bag.append((to, m))
        if s.keeps("one place") and any(it["to"] == to and it["m"] == m and it["on"] is None for it in s.q):
            return
        if s.keeps("one name"):      # a repeat takes the place of the copy that is owed
            s.q = [it for it in s.q if not (it["to"] == to and it["m"] == m and it["on"] is not None and m[0] != 2)]
        s.q.append(dict(to=to, m=m, sid=sid, role=role, on=None, only=on))
        s.keeps("memory only") or s.medium.append(m)

    def wait(s):
        """The end of a wait: a silent link ends, bundles leave, and open fetches go out again."""
        s.time += 1
        for c, C in list(s.conn.items()):
            C["quiet"], now = C.get("quiet", 0) + 1, s.patience.setdefault(C["peer"], 2)
            if C["quiet"] > (C.setdefault("length", now) if s.keeps("own length") else now) and s.keeps("silence ends"):
                if s.time - s.grown.get(C["peer"], -now) >= now or not s.keeps("slow growth"):
                    s.patience[C["peer"]], s.grown[C["peer"]] = 2 * now, s.time
                s.end(c)
        for key in sorted({(to, m[5:13]) for to, m in s.bag}):
            fs = [m[5:] for to, m in s.bag if (to, m[5:13]) == key]
            if len(fs) >= 2 or s.keeps("bundle wait"):
                s.bag = [b for b in s.bag if (b[0], b[1][5:13]) != key]
                s.hand(key[0], message(3, bundle(fs)), key[1])
        for (kind, d), F in s.fetches.items():
            for v in F["all"] if s.keeps("all voters") else F["all"][:1]:
                F["asked"].add(v)
                s.hand(v, message(2, bytes([3, kind]) + d))

    def link_of(s, it):
        if it["only"] is not None:
            return it["only"]
        side = [c for f, c in s.live.items() if f[:2] == (it["to"], "side") and (s.conn[c]["E"] or s.role == "sequencer" or not s.keeps("side by end"))]
        if it["m"][0] == 2:
            if s.role == "sequencer" and s.keeps("reply role"):
                side = [c for c in side if s.conn[c]["extra"] == bytes([it["role"]])]
            return side[-1] if side else None
        c = s.live.get((it["to"], "frame", it["sid"] if s.form["renew"] == "session" else b"", False))
        return side[-1] if c is None and side and not s.keeps("no frames on side") else c

    def short(s, cls): return cls == 3 and not s.forms("bundle sealed") or cls == 2 and not s.forms("side sealed")

    def seal(s, c, m, whole=True):
        C = s.conn[c]
        if C["sent"] >= WRAP and s.keeps("count wrap"):
            return s.end(c)
        k, C["sent"] = C["sent"] % WRAP, C["sent"] + (not (whole and m[0] == 0) or s.keeps("marked counted"))
        whole and s.net.recs.append((C["out"], C["x"], m))
        if whole and s.short(m[0]):      # a stream by the count, under a tag of one byte
            text = xor(m, flow(len(m), "stream", C["out"], k))
            return dict(head=m[0], k=k, tag=flow(1, "mac", C["out"], k, text), text=text)
        head, m = (None, m) if s.forms("class tagged") or not whole else (m[0], m[1:])
        tag = flow(32, "tag", C["out"], k, m)
        return dict(head=head, k=k, tag=tag, text=xor(m, flow(len(m), "siv", C["out"], tag)))

    def records(s, c, it):
        C = s.conn[c]
        m = pad(C["x"], it["m"]) if C["kind"] == "frame" or it["m"][0] == 1 else it["m"]
        it["on"] = c
        C["items"].append(it)
        if s.forms("one record"):
            return [s.seal(c, m)]
        s.net.recs.append((C["out"], C["x"], m))
        return [bytes([i + CHUNK >= len(m)]) + m[i:i + CHUNK] for i in range(0, len(m), CHUNK)]

    def due(s, c):
        its = [it for it in s.q if it["on"] is None and s.link_of(it) == c]
        if not s.keeps("only ping"):
            return sorted(its, key=lambda it: len(it["m"]))
        return sorted(its, key=lambda it: not (it["m"][0] == 2 and it["m"][5] == 32)) if s.keeps("ping first") else its

    @step("c", "room?")
    def pump(s, c, room=10 ** 6):
        """Whole messages, while the bytes of this turn last."""
        out = []
        for it in s.due(c) if s.at(c, "open")["begun"] is None else ():
            if room <= 0 or c not in s.conn:
                break
            room -= len(it["m"])
            out += [r if isinstance(r, dict) or r is None else s.seal(c, r, False) for r in s.records(c, it)]
        return [r for r in out if r]

    @step("c")
    def begin(s, c):
        """The first part of the next message leaves."""
        C, its = s.at(c, "open"), s.due(c)
        if not its or C["begun"]:
            raise Refused("nothing")
        rs = s.records(c, its[0])
        if isinstance(rs[0], dict):
            cut = len(rs[0]["text"]) - 8
            C["begun"] = dict(sid=its[0]["sid"], rest=rs[0]["text"][cut:])
            return [rs[0] | dict(text=rs[0]["text"][:cut], more=True)]
        C["begun"] = dict(sid=its[0]["sid"], rest=rs[-1][1:])      # the last part is sealed when it leaves, under the key of that time
        return [s.seal(c, r, False) for r in rs[:-1]]

    @step("c")
    def rest(s, c):
        C = s.at(c, "open")
        B, C["begun"] = C["begun"], None
        return [dict(head=None, k=0, tag=b"", text=B["rest"])] if s.forms("one record") else [s.seal(c, b"\1" + B["rest"], False)]

    @step("c")
    def confirm(s, c):
        C = s.at(c, "open")
        if not s.form["confirm"]:
            raise Refused("form")
        if s.due(c) and not s.keeps("confirm first"):
            return []
        m = message(0, u32(C["handed"] + (C["part"] is not None and not s.keeps("confirm handed"))))
        return [s.seal(c, m) if s.forms("one record") else s.seal(c, b"\1" + m, False)]

    @step("c")
    def keep(s, c):
        """An empty record."""
        s.at(c, "open")
        return [s.seal(c, message(0, b""))]

    @step("c", "count")
    def transport_ack(s, c, count):
        C = s.at(c, "open")
        s.need(confirm_tagged=False)
        s.confirmed(C, count)

    def confirmed(s, C, count):
        done = C["items"][:count] + ([it for it in s.q if it["to"] == C["peer"]][:count] if count > len(C["items"]) else [])
        s.q = [it for it in s.q if not any(it is d for d in done)]

    @step("c", "head", "k", "tag", "text", "more?")
    def take(s, c, head, k, tag, text, more=False):
        C = s.at(c, "open")
        if C["part"]:
            P, C["part"] = C["part"], None
            head, k, tag, text = P["head"], P["k"], P["tag"], P["text"] + text
        s.fail(c, count_wrap=C["got"] < WRAP)
        if not s.keeps("no small cap") and len(text) > 100:
            s.end(c)
            raise Refused("cap")
        if more:
            C["part"] = dict(head=head, k=k, tag=tag, text=text)
            return True
        k = C["got"] % WRAP if s.keeps("own count") else k
        if head in (2, 3) and s.short(head):
            m, good = xor(text, flow(len(text), "stream", C["inn"], k)), tag == flow(1, "mac", C["inn"], k, text)
        else:
            m = xor(text, flow(len(text), "siv", C["inn"], tag))
            good = tag == flow(32, "tag", C["inn"], k, m)
            m = m if s.forms("class tagged") or not s.forms("one record") else bytes([head or 0]) + m
        s.fail(c, tag=good)
        C["got"], C["quiet"] = C["got"] + (m[0] != 0 or not s.forms("one record") or s.keeps("marked counted")), 0
        if not s.forms("one record"):
            C["chunks"] += m[1:]
            if not m[0]:
                return True
            m, C["chunks"] = C["chunks"], b""
        return s.route(c, C, m)

    def route(s, c, C, m, part=False):
        """Table B."""
        cls, b, frm = m[0], m[5:], C["peer"]
        if not part:
            s.fail(c, length_fills=num(m[1:5]) == len(b))
            if cls == 0 and not b and s.keeps("empty passes"):
                return True
            if cls == 0 and s.form["confirm"] and len(b) == 4:
                s.fail(c, count_at_most=num(b) <= len(C["items"]))
                return s.confirmed(C, num(b)) or True
            s.fail(c, class_by_kind=cls in ((1, 3) if C["kind"] == "frame" else (2,)), frame_cap=cls != 1 or len(b) <= LARGEST)
            C["handed"] += 1
        say = lambda rule, f: frm if s.keeps(rule) or f[:8] not in s.ses else (s.ses[f[:8]]["com"][f[10] - 1:f[10]] or (frm,))[0]
        if cls == 1 and len(b) >= NAME:
            verdicts = [s.on_frame(say("sender frame", b), pad(C["x"], m)[5:])]
        elif cls == 3:
            verdicts = [s.on_frame(say("sender bundle", f), f) for f in unbundle(b) or ()]
        elif cls == 2 and b:
            s.need(type_by_role=b[0] in TYPES[s.role])
            frm = b[1:33] if b[0] in (1, 21) and not s.keeps("sender class 2") else frm
            verdicts = [s.serve(c, frm, b) if b[0] == 3 else s.take_object(frm, b[1:]) if b[0] == 4 else s.on_class2(frm, b, c)]
        else:
            verdicts = ["shape"]
        if any(v != "ok" for v in verdicts) and not s.keeps("no end at verdict"):
            s.end(c)
        return True

    def fetch(s, kind, d, voters):
        s.fetches[kind, d] = dict(all=list(voters), asked={voters[0]})
        s.hand(voters[0], message(2, bytes([3, kind]) + d))

    def serve(s, c, frm, b):
        x = s.public.get((b[1], b[2:])) if len(b) == 34 else None
        x = s.other.get(b[2:]) if x is None and not s.keeps("served store") else x
        x is None or s.hand(frm, message(2, b"\4" + x), on=c)
        return "ok"

    def take_object(s, frm, x):
        asked = [k for k, F in s.fetches.items() if frm in F["asked"] or not s.keeps("asked node")]
        fits = [k for k in asked if digest(KINDS[k[0]], x[:-32] if k[0] == 2 else x) == k[1] or not s.keeps("fetch digest")]      # one test stands for that of the carrier and that of the library
        if fits and fits[0][0] == 2 and not s.net.valid(s.approved[0][0], x[-32:], "endorsement", fits[0][1]):      # one signature stands for the CERT
            s.keeps("output stays") or s.fetches.pop(fits[0])
            return "cert"
        if fits:
            del s.fetches[fits[0]]
            s.objects[fits[0]] = x
            return s.on_entry(x[:8], x[8], x[9:]) if fits[0][0] == 1 else "ok"      # the place that named the digest is the log's state
        if asked and not s.keeps("fetch stays"):
            del s.fetches[asked[0]]
        if len(x) > 8 and not s.keeps("open fetch"):
            return s.on_entry(x[:8], x[8], x[9:])
        return "dropped"

    def memory(s):
        """A late read of memory. It shows the identity key, all keys, the queues and the frames of sessions that are not erased."""
        s.net.tell(s.sk, s.secret, *s.litter, *[x for C in s.conn.values() for x in s.secrets(C)])
        s.net.clear += [it["m"] for it in s.q] + [message(1, frame(k, v[1])) for k, v in s.taken.items()]

    def media(s):
        s.net.tell(s.sk, *[x for x in s.medium if len(x) == 32])
        s.net.clear += [x for x in s.medium if len(x) != 32]

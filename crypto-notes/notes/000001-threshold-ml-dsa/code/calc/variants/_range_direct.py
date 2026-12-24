"""Range keys with parcels that travel directly (proofs/range-keys.md, Table E): hosts, and the coordinator around round 4. Used by range_forms_inputs.py.

A request of round 4 is one flat list, as the bytes of the specification are one string: for each flagged dealer its front, then the ciphertext and the values of the item.
"""
from _range_forms_parties import *

size_of = lambda net, N, nl, b, i, l: 1 + (0 if l in base_of(i, N) else nl * W + masks(net, b["scores"]))
flat = lambda p: [p["ct"]] + [int(v) for v in p.get("item", ())]
front_of = lambda d: {k: d[k] for k in ("header", "seal", "cms")}
def formed(p): return isinstance(p, dict) and set(p) <= {"ct", "item"} and isinstance(p.get("ct"), bytes) and ("item" not in p or isinstance(p["item"], np.ndarray) and p["item"].ndim == 1 and p["item"].size > 0)


def take(x, flags, tokens):
    """Round 4 of the process, as in the base: it cuts the request at the lengths that it forms. It reads no part at its own place. A wrong total length ends its part, and a part that does not parse is missing."""
    at0, dealings = 0, {}
    for i in flags:
        if i == x.i: continue
        n = size_of(x.net, x.N, x.nl, x.b, i, x.i); part, at0 = tokens[at0:at0 + 1 + n], at0 + 1 + n
        if len(part) == 1 + n and isinstance(part[0], dict) and isinstance(part[1], bytes) and all(isinstance(v, int) for v in part[2:]):
            dealings[i] = part[0] | dict(parcel=dict(ct=part[1]) | ({} if n == 1 else dict(item=np.array(part[2:], np.int64))))
    if at0 != len(tokens):
        if not x.over and x.round == 4: x.over = True
        x.net.refused.append((x.name, "check", "base: malformed")); return None
    return x.check(dealings=dealings)


class Post(Party):
    """The host of the processes of one party. All that it keeps here goes with the process."""
    def __init__(s, net, name): super().__init__(net, "host %s" % name); s.x, s.rec, s.kept, s.box, s.passed, s.cache = {}, {}, {}, {}, set(), {}
    def join(s, x, disk, want, terms, lives):
        """The host forms sid and all lengths from its disk, the words of its caller and the request, and keeps the keys of the reply."""
        r = x.join(lives=lives); N, b = len(disk["list"]["keys"]), disk["build"]
        if r:
            sid = sid_of(dict(rho=RHO, lid=H("list", disk["list"]), rule=rule_of(s.net, b, N), want=want, lives=lives, terms=terms, byte=byte_of(s.net, b)))
            s.x[sid], s.rec[sid] = x, dict(ek=r["ek"], size={i: size_of(s.net, N, lots_of(N, want), b if s.keeps("the number of scores in the lengths") else build(), i, s.at(r)) for i in r["ek"]})
        return r
    def at(s, r): return next(i for i in r["digests"] if i not in r["ek"])
    def proc(s, sid): base(sid in s.x, "no process"); return s.rec[sid]
    def slot(s, sid, i): return (sid if s.keeps("a parcel is filed by sid") else None, i)
    def long(s, rec, i, p): return formed(p) and len(flat(p)) == rec["size"][i]
    def cut(s, sid, i, d):
        """After Deal. Gives the reply for the requester and the messages for the other hosts."""
        parcels = d.pop("parcels"); s.rec[sid]["i"], s.kept[sid] = i, parcels if s.keeps("the dealer's host keeps its parcels") else {}
        return d, {l: dict(sid=sid, by=i, parcel=p) for l, p in parcels.items()}
    @step("sid", "by", "parcel")
    def parcel(s, sid, by, parcel):
        rec = s.proc(sid); base(by in rec["ek"] and formed(parcel), "dealer")
        s.need(the_length_at_arrival=s.long(rec, by, parcel), a_parcel_that_passed_stays=s.slot(sid, by) not in s.passed)
        s.box[s.slot(sid, by)] = parcel; return True
    @step("sid", "ask", "headers")
    def ask(s, sid, ask, headers):
        rec, lack = s.proc(sid), []
        for i, h in headers.items():
            if i not in rec["ek"]: continue
            p = s.box.get(s.slot(sid, i))
            if p is not None and (not s.keeps("the leaf at the ask") or h["leaves"].get(rec["i"]) == leaf_of(rec["ek"][i], p)): s.passed.add(s.slot(sid, i))
            else: lack.append(i)
        return dict(by=rec["i"], link=rec["i"], sid=sid, ask=ask, lack=lack)  # link is the end that the link shows
    @step("sid", "l")
    def fetch(s, sid, l): base(l in s.kept.get(sid, {}), "no such parcel"); return s.kept[sid][l]
    @step("sid", "fronts", "relayed")
    def fourth(s, sid, fronts, relayed):
        rec, flags, tokens, used = s.proc(sid), [], [], {}
        for i in sorted(fronts):
            if i not in rec["ek"] and s.keeps("the own front is left out"): continue
            kept, sent = s.box.get(s.slot(sid, i)), relayed.get(i)
            if sent is not None and not (formed(sent) and (s.long(rec, i, sent) or not s.keeps("the length of a relayed parcel at the host"))): sent = None
            p = (sent or kept) if s.keeps("a relayed parcel goes first") else (kept or sent)
            if p is None and s.keeps("the flag is cleared"): continue
            flags.append(i); tokens += [fronts[i]] + (flat(p) if p else []); used[i] = p
        key = H(sid, fronts, relayed) if s.keeps("the cache reads the request as it came") else H(sid, flags, tokens)
        if key not in s.cache:
            out = take(s.x[sid], flags, tokens); base(out is not None, "the process refused"); s.kept.pop(sid, None)
            s.cache[key] = out | dict(parcels={i: used[i] for i in out["shown"]} if s.keeps("a complaint brings its parcel") else {})
        return s.cache[key]


class Direct(Lead):
    """The coordinator. It holds no parcel but those that it has tested."""
    D, asks, heard, sent = None, 0, None, None
    @step("dealings")
    def fronts(s, dealings):
        base(s.sent is None, "round 4 is open")
        if s.D is not None and not s.keeps("a late dealing comes in"): base(False, "twice")
        ok = lambda i, d: i in s.joins and H("ek", d["seal"][0]) == s.inputs["lives"][i] and s.net.valid(*d["seal"], "deal", head_of(s.sid, i, d["header"])) and H(d["cms"]) == d["header"]["cms"] and \
            H(d["bodies"]) == d["header"]["bodies"] and len(d["cms"]) == s.nl and len(d["header"]["leaves"]) == s.N and d["header"]["sigma"].shape == (s.f + 1, s.b["scores"])
        D, old = {i: d | dict(parcels={}) for i, d in dealings.items() if ok(i, d)}, s.D or {}
        D = D | old if s.keeps("a front that passed stays") else old | {i: d | dict(parcels=old.get(i, d)["parcels"]) for i, d in D.items()}; base(len(D) >= s.N - s.f, "too few")
        s.D, s.asks, s.heard, s.out, s.told, s.wants = D, s.asks + 1 if s.keeps("a new number for each ask") else 1, None, set(), set(), []
        return dict(sid=s.sid, ask=s.asks, headers={i: d["header"] for i, d in s.D.items()})
    @step("reports")
    def wanted(s, reports):
        s.heard = {}
        for r in reports:
            l = r["by"]
            if r["link"] != l and s.keeps("a report comes from its sender") or (r["sid"], r["ask"]) != (s.sid, s.asks) and s.keeps("a report is bound to its ask"): continue
            if l in s.heard or l not in s.joins and s.keeps("reports from flagged parties"): continue
            s.heard[l] = lack = [i for i in r["lack"] if i in s.D and (i != l or not s.keeps("a report on another dealer"))]; s.wants += [(i, l) for i in lack]
            if not s.keeps("a report drops nobody"): s.told |= set(lack)
        return s.wants
    def supply(s, i, l, p, where):
        ok = l in s.joins and i != l and formed(p) and (len(flat(p)) == size_of(s.net, s.N, s.nl, s.b if s.keeps("the number of scores in the lengths") else build(), i, l) or not s.keeps("the length " + where)) and \
            (s.D[i]["header"]["leaves"][l] == leaf_of(s.joins[l]["ek"][i], p) or not s.keeps("the leaf " + where))
        if ok: s.D[i]["parcels"].setdefault(l, p)
        return ok
    @step("parcels")
    def relay(s, parcels):
        """Takes parcels from any source, and gives the requests of round 4."""
        s.need(the_ask_comes_before_round_4=s.heard is not None)
        for i, l in s.wants: [s.supply(i, l, p, "at the relay") for p in parcels.get((i, l), [])]
        if s.sent is None or not s.keeps("the drop stays"): s.out = s.told | {i for i, l in s.wants if l not in s.D[i]["parcels"] and s.keeps("a dealer whose parcel fails is dropped")}
        if s.sent is not None and s.keeps("the request is stored"): return s.sent
        s.need(a_quorum_of_dealers_is_left=len(set(s.D) - s.out) >= s.N - s.f)
        if not s.keeps("a drop names nobody"): s.named |= s.out
        s.sent = {l: dict(sid=s.sid, fronts={i: front_of(d) for i, d in s.D.items()}, relayed={i: d["parcels"][l] for i, d in s.D.items() if l in d["parcels"]}) for l in s.joins}
        return s.sent
    @step("verdicts")
    def count(s, verdicts):
        base(len(verdicts) >= s.N - s.f, "too few")
        for l, v in verdicts.items():
            for i, dk in v["shown"].items():
                if i not in s.D or i == l or l not in s.joins or i in s.out and not s.keeps("a complaint on a dropped dealer is judged"): continue
                if i in v["parcels"]: s.supply(i, l, v["parcels"][i], "at a complaint")
                d = s.D[i]; p = d["parcels"].get(l)
                if p is None:
                    if not s.keeps("no name with no parcel"): s.named.add(l)
                    continue
                hit = flow(32, "kem", dk) == s.joins[l]["ek"][i] and passes(s.net, s.sid, i, l, s.N, s.nl, s.b["scores"], d["header"], p, dk) is None
                (s.convicted if hit else s.named).add(i if hit else l)
        counted = sorted(i for i in s.D if i not in s.convicted | s.barred | s.out); base(len(counted) > s.f, "spoiled")
        return s.pick(s.fresh(32), counted)

"""Operators, clients and nodes for gyre_operators_inputs.py: the steps of Tables C and D in proofs/gyre-async.md."""
import copy

from _gyre_operators_base import *


class Crash(Exception): pass
def ledger(name, fields): return dict(name=name, fields=fields, ns=H("ns", name, fields), named={}, keys={}, confirmed={}, placed={}, table={}, listed=set(), dropped=set(), disks={}, blank=None, beside={}, notes={}, tasks={}, waiting={}, copies=set(), keyof={}, store={}, words=set(), passes=set(), marks={}, counter=0, msgs=set())


class Operator(Party):
    """L is the ledger, on a lasting store. bad names the parts whose check fails. A word arrives with frm, the sender that the channel shows."""
    def __init__(s, n, name): super().__init__(n, name); s.L, s.bad, s.machines, s.template, s.crash, s.link = None, set(), {}, None, None, n.rng.bytes(32)
    def sound(s):
        s.need(failed_part_stops=not s.bad)
        for part in s.bad: s.L[part] = ledger(0, 0)[part]
        s.bad = set()
    def word(s, label, **f): return dict(f, label=label, name=s.L["name"], frm=s.name)
    def hear(s, label, w):
        if w.get("label") != label or w.get("name") != s.L["name"]: raise Refused("label")
    def entry(s, d): return next(((k, *v) for k, v in s.L["table"].items() if dig(v[0]) == d), None)
    def num(s, d):
        e = s.entry(d)
        if not e: raise Refused("no entry")
        return e[0]
    def is_listed(s, d): return d in s.L["listed"]
    def pick(s, ok):
        if not ok: raise Refused("not held")

    @step("name", "fields", "entries", "blank", "dropped")
    def join(s, name, fields, entries, blank, dropped):
        s.need(first_ledger=not s.L or s.L["name"] != name); old = s.L
        s.L = ledger(name, fields) | dict(table=dict(entries), blank=blank, dropped=set(dropped) if s.keeps("marks at a join") else set()) | (dict(disks=old["disks"]) if old else {}); return True
    @step("number", "f", "T", "ops")
    def name_committee(s, number, f, T, ops):
        s.sound(); s.pick(1 <= f and 2 * f + 1 <= T <= len(ops) and number not in s.L["table"]); s.need(one_naming_for_a_number=number not in s.L["named"]); s.L["named"][number] = (f, T, ops); return True
    @step("number", "seat")
    def make_disk(s, number, seat):
        s.sound(); L, n = s.L, s.net; s.pick(number in L["named"] and L["named"][number][2][seat - 1] == s.name)
        if (number, seat) not in L["disks"]:
            old = next(iter(L["disks"].values()), None)
            if old and not s.keeps("new disk"): vk = old
            else:
                m = s.machines.pop("next", None) or Machine(n); sk, vk = n.pair("sig"); seed = n.rng.bytes(64) if s.keeps("own seeds") or not s.template else s.template
                d = disk(n, L["ns"], sk, vk, seed); m.write("disk", d); m.medium["image"] = dict(d); s.need(read_back=whole(m.medium["disk"])); s.machines[vk], m.drawn = m, d
                if not s.keeps("a link for each machine"): m.link = s.link
            L["disks"][number, seat] = vk
        vk = L["disks"][number, seat]; return s.word("key", number=number, seat=seat, key=vk, sig=n.sign(s.machines[vk].drawn["sk"], "seat", L["name"], number, seat, s.name))
    @step("w")
    def learn_key(s, w):
        s.sound(); s.hear("key", w); L = s.L; s.pick(w["number"] in L["named"]); s.need(key_from_its_operator=L["named"][w["number"]][2][w["seat"] - 1] == w["frm"], signed_by_the_key=s.net.valid(w["key"], w["sig"], "seat", L["name"], w["number"], w["seat"], w["frm"]))
        place = w["number"], w["seat"]; s.need(first_key=L["keys"].get(place, w["key"]) == w["key"]); L["keys"][place] = w["key"]
        if "counts" in w and not s.keeps("counts from the naming"): L["named"][w["number"]] = (*w["counts"], L["named"][w["number"]][2])
        return True
    def clean(s, number, keys):
        s.pick(len(set(keys)) == len(keys)); s.need(no_key_of_another_entry=not any(set(keys) & set(c[2]) for k, (c, _) in s.L["table"].items() if k != number))
    @step("number")
    def confirm(s, number):
        """On a chain committee 1 is the one that ns names, and all others sit by rising key."""
        s.sound(); L = s.L; s.pick(number in L["named"]); f, T, ops = L["named"][number]; keys = tuple(L["keys"].get((number, j + 1)) for j in range(len(ops))); s.pick(None not in keys)
        place = sorted(zip(keys, ops)) if L["fields"][0] == "chain" and number != 1 else list(zip(keys, ops)); keys = tuple(k for k, _ in place)
        s.clean(number, keys); com = f, T, keys; s.need(one_digest=L["confirmed"].get(number, com) == com); L["confirmed"][number] = com
        L["placed"][number] = tuple(o for _, o in place)
        return s.word("confirm", number=number, digest=dig(com), ops=L["placed"][number] if s.keeps("by position in a confirmation") else ops)
    @step("number", "words")
    def enter(s, number, words):
        s.sound(); L = s.L; s.pick(number in L["confirmed"]); s.need(entries_never_change=number not in L["table"]); com, ops = L["confirmed"][number], L["named"][number][2]
        for w in words: s.hear("confirm", w)
        good = [w for w in words if (w["number"], w["digest"]) == (number, dig(com)) and (w["ops"] == (L["placed"][number] if s.keeps("by position in a confirmation") else ops) or not s.keeps("operators in a confirmation"))]
        said = {w["frm"] for w in good} if s.keeps("confirm from its operator") else {w.get("claims", w["frm"]) for w in good}
        s.need(all_seats_confirm=set(ops) <= said); L["table"][number] = com, L["placed"][number] if s.keeps("operators stand by position") else ops; return True
    @step("number")
    def say_entry(s, number): s.sound(); s.pick(number in s.L["table"]); com, ops = s.L["table"][number]; return s.word("entry", number=number, digest=dig(com), ops=ops)
    @step("words", "com", "by")
    def enter_late(s, words, com, by):
        s.sound(); L, w0 = s.L, words[0]; number, ops = w0["number"], w0["ops"]
        for w in words: s.hear("entry", w)
        if by in L["table"]: s.need(speakers_listed=s.is_listed(dig(L["table"][by][0]))); f, who = L["table"][by][0][0], L["table"][by][1]
        else: s.pick(by == number and by in L["named"]); f, _, who = L["named"][by]
        said = {w["frm"] for w in words if (w["number"], w["digest"]) == (number, dig(com)) and (w["ops"] == ops or not s.keeps("operators in an entry word"))}
        s.need(count_of_entry_words=sum(o in said for o in who) > f); s.pick(len(ops) == len(com[2]) == len(set(com[2])) and not s.entry(dig(com)))
        s.need(free_number_at_an_entry=number not in L["table"])
        if not s.keeps("old keys untested at an entry by words"): s.clean(number, com[2])
        if not s.keeps("own keys untested at an entry by words"): s.pick(all(k == number for (k, _), vk in L["disks"].items() if vk in com[2]))
        s.need(confirmed_digest_at_its_number=all(k == number for k, c in L["confirmed"].items() if c == com))
        if number not in L["table"] or not s.keeps("entries never change"): L["table"][number] = com, ops
        return True
    @step("number")
    def list(s, number): s.sound(); s.pick(number in s.L["table"]); d = dig(s.L["table"][number][0]); s.need(dropped_for_good=d not in s.L["dropped"]); s.L["listed"].add(d); s.firm(); return True
    def off(s, d):
        L = s.L; L["listed"].discard(d); signer = lambda t: L["tasks"][t][1] if s.keeps("signer noted with the task") else L["store"].get(t[1], dict(out={}))["out"].get("signer")
        L["tasks"] = {t: x for t, x in L["tasks"].items() if d not in (t[2], x[0]) and (signer(t) != d or not s.keeps("tasks go with the signer"))}
    @step("number")
    def withdraw(s, number): s.sound(); s.pick(number in s.L["table"]); s.off(dig(s.L["table"][number][0])); return True
    @step("out", "cert", "signer", "op", "frm?")
    def store(s, out, cert, signer, op, frm="z"):
        """frm is the sender. An output waits, under a cap of four for each sender, until its signer is listed or a stored trail holds it. One that several send counts for each, and goes when it has given way at all of them."""
        L, h = s.L, hsh(out); rec = dict(out=out, cert=cert, signer=signer, op=op)
        if not s.keeps("filed after the tests"): L["store"].setdefault(h, rec)
        s.need(endorsed=s.net.endorsed(L["ns"], out, cert, signer), open_gives_sid=op is None or sid_of(L["ns"], op) == out["sid"]); new = h not in L["store"]; r = L["store"].setdefault(h, rec); r["op"] = r["op"] or op
        if new: L["waiting"][h] = set()
        L["waiting"].get(h, set()).add(frm); s.firm(); mine = [x for x, y in L["waiting"].items() if frm in y and not s.is_listed(L["store"][x]["out"]["signer"])]
        for x in mine[:-4]:
            L["waiting"][x].remove(frm)
            if not L["waiting"][x]: del L["waiting"][x], L["store"][x]
        return True
    def firm(s, hs=()):
        L = s.L; L["waiting"] = {x: y for x, y in L["waiting"].items() if x in L["store"] and x not in hs and not (s.keeps("an output stays once listed") and s.is_listed(L["store"][x]["out"]["signer"]))}
    @step("h")
    def hand(s, h): s.pick(h in s.L["store"]); return s.L["store"][h]
    @step("t", "claim?")
    def approve(s, t, claim=None):
        s.sound(); L = s.L; kind, h, target, _ = t; rec = L["store"].get(h)
        if kind != "sign": s.need(target_listed=s.is_listed(target))
        if kind != "keygen":
            if not rec: s.need(output_stored=False); s.pick(claim and hsh(claim) == h); rec = dict(out=claim)
            out = rec["out"]; src = dig(out["com"]); s.pick(s.is_listed(src)); s.need(signer_listed=s.is_listed(out["signer"]))
        if kind == "reshare":
            what = out["key"] or h
            if not out["key"] and L["fields"][0] == "sequencers": s.need(one_blank=L["blank"] in (None, h))
            same = target == src; s.need(refresh_has_another_signer=not same or not out["key"] or out["signer"] != src)
            s.need(order_rises=lambda: same or s.num(target) > s.num(src)); noted = L["beside"].get(target, what)
            s.need(one_key_for_a_target=what in (noted, L["keyof"].get(noted)))
            if not out["key"]: L["blank"] = L["blank"] or h
            L["beside"].setdefault(target, what)
        L["tasks"][t] = (src, out["signer"]) if rec else (target, None); L["notes"][t] = L["tasks"][t][0], bool(kind == "reshare" and same and out["key"]), bool(kind == "reshare" and not out["key"]); return True
    @step("h")
    def learn_group_key(s, h):
        s.sound(); L = s.L; s.pick(h in L["store"] and L["blank"] in L["store"]); r, b = L["store"][h], L["store"][L["blank"]]["out"]; s.pick(r["op"] and r["out"]["key"] and s.is_listed(r["out"]["signer"]))
        s.need(open_names_the_blank=r["op"]["task"][:2] == ("reshare", L["blank"]), blank_committee_signed=r["out"]["signer"] == dig(b["com"])); s.pick(dig(r["out"]["com"]) == r["op"]["task"][2])
        return s.word("group key", key=L["keyof"].setdefault(L["blank"], r["out"]["key"]))
    @step("key", "msg")
    def approve_message(s, key, msg): s.L["msgs"].add((key, msg)); return True
    def answer(s, task=None, com=None, msg=None):
        L = s.L
        if s.bad and s.keeps("failed part stops"): return False
        if task in s.net.state: return True  # B8: the state of a chain gives this task
        if task: return task in L["tasks"] if s.keeps("task whole") else any(t[:2] == task[:2] for t in L["tasks"])
        if com: return s.is_listed(dig(com)) or not s.keeps("answer from the list") and s.entry(dig(com)) or not s.keeps("committee whole") and any(set(c[2]) == set(com[2]) and s.is_listed(dig(c)) for c, _ in L["table"].values())
        return msg in L["msgs"]
    @step("q", "x", "vk")
    def reply(s, q, x, vk): ok = bool(s.answer(**q)); return dict(q=q, x=x, ok=ok, tag=H(s.machines[vk].link, vk, q, x, ok))
    def start(s, vk):
        try:
            s.sound(); L, m = s.L, s.machines.get(vk); s.pick(m and vk in L["disks"].values() and ("destroy", vk) not in L["marks"])
            d = m.medium.get("disk"); s.pick(whole(d))
        except Refused as e: return s.net.refused.append((s.name, "start", e.args[0]))
        L["counter"] += s.keeps("counter at each start"); p = Process(s.net, s, d, m, H("life", b"" if s.net.stuck else s.net.rng.bytes(32), L["counter"], m.name)); m.running.append(p); return p
    def resume(s, p):
        if not s.keeps("no snapshot"): c = p.copy(); p.m.running.append(c); return c
    def joined(s, h, vk): s.L["passes"].add((h, vk))
    @step("h", "pos")
    def keep(s, h, pos):
        s.sound(); L = s.L; s.pick(h in L["store"] and L["store"][h]["op"]); r = L["store"][h]; out, t = r["out"], r["op"]["task"]; vk = out["com"][2][pos - 1]; s.pick(vk in L["disks"].values())
        s.need(noted_task=t in L["notes"], a_resharing=t[0] == "reshare"); s.need(W5_at_a_keep=s.net.w5(L["ns"], **r, source=L["notes"].get(t, [out["signer"]])[0]), signer_listed_at_keep=s.is_listed(out["signer"]))
        s.need(a_pass=any(x == h for x, _ in L["passes"])); s.need(pass_at_this_position=(h, vk) in L["passes"] or all(x != h for x, _ in L["passes"]), encrypted=not out["ent"][pos - 1][1])
        L["words"].add((s.name, h, pos)); return s.word("kept", h=h, pos=pos)
    @step("w")
    def hear_kept(s, w): s.hear("kept", w); s.L["words"].add((w["frm"], w["h"], w["pos"]) if s.keeps("distinct positions") else (w["frm"], w["h"], w["pos"], len(s.L["words"]))); return True
    def starts(s, d):
        """The committees whose outputs may start a trail of d, or None if any may. A resharing from a blank output counts toward the committee that made it too."""
        src = {x for t, (x, refresh, blank) in s.L["notes"].items() if t[0] == "reshare" and not refresh and (t[2] == d or blank and x == d)}
        if not src: return None
        out = {d}
        for x in src - {d}:
            more = s.starts(x) if s.num(x) < s.num(d) else set()
            if more is None: return None
            out |= more
        return out
    def key_of(s, d):
        L = s.L; noted = L["beside"].get(d) or next((L["beside"][dig(c)] for c, _ in L["table"].values() if dig(c) in L["beside"] and set(c[2]) & set(L["disks"].values())), None)
        return L["keyof"].get(noted, noted) if noted else L.get("app key")
    def test_trail(s, number, hs, final):
        s.sound(); L = s.L; s.pick(hs and all(h in L["store"] for h in hs)); outs = [L["store"][h]["out"] for h in hs]; last = outs[-1]
        d = dig(L["table"][number][0]) if number in L["table"] else None; key, may = s.key_of(d), s.starts(d) if d else None; s.pick(key and all(o["key"] for o in outs))
        s.need(key_of_the_trail=all(o["key"] == key for o in outs), each_signed_the_next=all(dig(a["com"]) == b["signer"] for a, b in zip(outs, outs[1:])), start=may is None or outs[0]["signer"] in may)
        c = dig(last["com"]); s.need(last_committee_listed=s.is_listed(c)); up, by = s.num(c), s.num(last["signer"]); s.need(last_not_lower=up >= by); _, com, ops = s.entry(c)
        said = [w for w in L["words"] if w[1] == hs[-1] and 0 < w[2] <= len(ops) and (ops[w[2] - 1] == w[0] or not s.keeps("kept from its operator"))]
        s.need(count_of_kept=len({w[2:] for w in said}) > com[0])
        if L["fields"][0] == "chain":
            s.pick(final); s.need(certificate=s.net.valid(L["fields"][1], final["sig"], "block", final["hash"]), state_under_its_hash=final["hash"] == H("state", final["state"]), installed=final["state"] == hs[-1])
        return d, up, by, last["signer"]
    @step("number", "seat", "hs", "final")
    def destroy(s, number, seat, hs, final):
        d, up, by, signer = s.test_trail(number, hs, final); vk = s.L["disks"].get((number, seat)); s.pick(vk in s.machines)
        s.need(last_above_the_disk=up > number, signer_at_or_above=signer == d or by > number)
        s.firm(hs)
        if s.keeps("mark first"): s.L["marks"]["destroy", vk] = hs
        s.wipe(vk); return True
    def wipe(s, vk):
        m = s.machines.get(vk)
        if not m: return
        if s.keeps("processes end"): s.end(m)
        if s.crash: s.crash = None; raise Crash
        m.medium.pop("disk", 0)
        if s.keeps("each copy goes"): m.medium.pop("image", 0); [s.machines[c].medium.clear() for c in s.L["copies"] if c[0] == vk]
    @step("number", "hs", "final")
    def drop(s, number, hs, final):
        d, up, by, _ = s.test_trail(number, hs, final); s.pick(d); s.need(signer_above=by > number); s.pick(by > number or up > number)
        s.firm(hs); s.L["dropped"].add(d); s.off(d); return True
    def tidy(s):
        """It discards each output that its own committee signed and enough positions keep, which the rule bars."""
        if not s.keeps("discard none"):
            for h, r in list(s.L["store"].items()):
                if r["out"]["signer"] == dig(r["out"]["com"]) and sum(w[1] == h for w in s.L["words"]) > r["out"]["com"][0]: del s.L["store"][h]
    def backup(s): return copy.deepcopy(s.L)
    def restart(s, older=None):
        s.crash = None
        if older and not s.keeps("no older ledger"): s.L, s.bad = older, set()
        if s.keeps("marks are finished") and not s.bad: [s.wipe(k[1]) for k in s.L["marks"]]
    def end(s, m): [setattr(p, "up", False) for p in m.running]; m.running = []
    @step("vk")
    def copy_disk(s, vk):
        s.sound(); s.pick(vk in s.machines and ("destroy", vk) not in s.L["marks"]); c = vk, len(s.machines)
        if s.keeps("a copy is noted"): s.L["copies"].add(c)
        s.machines[c] = m = Machine(s.net); m.medium = dict(s.machines[vk].medium); return True
    def twin(s):
        """A second live copy of the ledger, which the rule bars."""
        if not s.keeps("one live ledger"): t = Operator(s.net, s.name); t.L, t.machines = s.backup(), s.machines; return t
    @step("L", "disks")
    def adopt(s, L, disks):
        """A party comes from another role with its disks and the marks dropped, which the rule bars."""
        s.need(no_party_moves=False)
        for vk, d in disks.items(): s.machines[vk] = m = Machine(s.net); m.medium = dict(disk=d)
        s.L["dropped"] |= L["dropped"]; s.L["listed"] -= L["dropped"]; s.L["disks"] |= L["disks"]; return True


class Client(Party):
    def __init__(s, n, name, ns, com, ops): super().__init__(n, "client"); s.launch, s.ns, s.com, s.ops, s.key, s.named = name, ns, com, ops, None, {}
    @step("words")
    def set_up(s, words):
        key = words[0]["key"]; good = [w["frm"] for w in words if (w["label"], w["name"], w["key"]) == ("group key", s.launch, key)]
        seats = [o for o in s.ops if o in good] if s.keeps("client: distinct positions") else [o for o in good if o in s.ops]
        s.need(client_count=len(seats if s.keeps("client: noted operators") else set(good)) > s.com[0]); s.key = key; return True
    @step("t", "com", "first?")
    def name_task(s, t, com, first=False):
        """Its application names the task and the session's committee. first marks key generation and a task from the blank output."""
        s.named[t] = dig(com), first; return True
    @step("t", "out", "cert", "signer", "op")
    def take_cert(s, t, out, cert, signer, op):
        if not (op["task"] == t and t in s.named and s.net.w5(s.ns, out, cert, signer, op, s.named[t][0])): raise Refused("library")
        s.need(key_of_a_cert=s.named[t][1] or out["key"] == s.key); del s.named[t]
        if not s.keeps("no key from a cert"): s.key = out["key"]
        return True
    @step("msg", "sig", "out?")
    def take_signature(s, msg, sig, out=None): return s.net.verify(s.key if s.keeps("stored key") or not out else out["key"], msg, sig) or None


class Node(Party):
    """It reads the blocks of a true chain and keeps what trails need."""
    def __init__(s, n): super().__init__(n, "node"); s.kept = {}
    @step("rec")
    def install(s, rec): s.kept[hsh(rec["out"])] = rec if s.keeps("node keeps the open") else rec | dict(op=None); return True
    @step("h")
    def serve(s, h): return s.kept.get(h)
    def age(s, live):
        if not s.keeps("node drops no output"): s.kept = {h: r for h, r in s.kept.items() if h == live}

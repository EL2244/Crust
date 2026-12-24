"""Hosts, and the steps of a process up to a ready pool, for glaze_sized_inputs.py (proofs/glaze-sized.md, Table 1)."""
from _sized_world import *


HOME = ((), 0)      # the entry that a host loads first


class Host:
    """A disk, the application and the starts of processes. Its calls come in under via = "host" or "app", which the transport sets."""

    def __init__(h, net, corrupt=False): h.net, h.corrupt, h.disk, h.serial = net, corrupt, {}, 0

    def load(h, p, name, entry=HOME):
        fresh = name not in p.keys
        out = p.load(via="host", name=name, entry=entry)
        if out and fresh and not h.corrupt:
            h.net.seen.act("start", name)
        return out

    def copy(h, p, name):
        """A copy of a loaded key with the integer and the last number of this pair, and no pool, which the last lines of section 2 count."""
        child = type(p)(h)
        child.keys = {name: dict(p.keys[name], entries=set(p.keys[name]["entries"]), life=h.net.rng.bytes(8))}
        child.al, child.last = {at: x for at, x in p.al.items() if at[:2] == p.slot(name)[:2]}, {name: p.last.get(name, 0)}
        h.net.seen.act("copy", name)
        return child

    def word(h, p, name, S, msg):
        """The application approves a message, in one word with a number of its own."""
        h.serial += 1
        if not h.corrupt and name in h.disk:
            h.net.seen.issued[id(h), h.serial] = name
            h.net.seen.words.add((name[0], tuple(S), h.net.ar.digest(h.disk[name]["pub"], msg)))
        w = dict(via="app", serial=h.serial, name=name, S=S, msg=msg)
        p.approve(**w)
        return w


class Pools(Party):
    def __init__(s, host):
        super().__init__(host.net, id(s), host.corrupt)
        s.host, s.keys, s.al, s.last, s.approved, s.asked, s.runs, s.pools, s.took = host, {}, {}, {}, set(), set(), {}, {}, {}

    def col(s, key, r, name, sent=None):
        """A column of a row, from the code."""
        return ROWS[r][name] if s.keeps(name + " from the code") else sent if sent is not None else key["desc"]["cols"].get(name, ROWS[r][name])

    def slot(s, name, S=()):
        return (name[0] if s.keeps("an integer for each key") else 0, name[1] if s.keeps("an integer for each party") else 0, () if s.keeps("one integer for all entries") else tuple(S))

    @step("desc")
    def take(s, desc):
        rows, mix = [ROWS.get(r) for r in desc["rows"]], variants(desc)
        s.need(rows_of_Table_2=all(x and x["ours"] for x in rows))
        if None in rows:
            raise Refused("no record")      # the code forms no column for this number
        s.need(version=desc.get("dealt") or desc["version"] == OURS, one_class=len({(x["T"], x["N"]) for x in rows}) == 1, one_form=len({x["form"] for x in rows}) == 1, cd=bool(mix),
               one_variant=not mix or len(set(mix.values())) <= 1,
               the_approved_variant=not mix or getattr(s.net, "want", None) in (None, any(mix.values())))      # with no word the caller approves what is named
        return True

    @step("via", "name", "entry")
    def load(s, via, name, entry):
        """One entry, for a set and a row. Its store says for which variant it was made."""
        s.need(the_host_loads=name in s.keys or via == "host")
        if name not in s.host.disk:
            return None
        disk = s.host.disk[name]
        mix = variants(disk["desc"]) or {r: True for r in disk["desc"]["rows"]}
        made = disk.get("made", any(mix.values()))
        s.need(the_variant_of_an_entry=made == any(mix.values()))
        if name not in s.keys:
            on = made and (s.keeps("the records decide") or disk["desc"]["version"] == OURS)
            s.keys[name] = dict(disk, entries=set(), life=s.net.rng.bytes(8), mix={r: m and on for r, m in mix.items()})
            s.keys[name]["paid"] = next((r for r, m in s.keys[name]["mix"].items() if m), None)
        key, at = s.keys[name], s.slot(name, entry[0])
        key["entries"].add((tuple(entry[0]), entry[1]))
        if key["paid"] and (at not in s.al or not s.keeps("later loads leave it")):
            s.al[at] = s.col(key, key["paid"], "a0") if s.keeps("nothing from a store") else key.get("al", s.col(key, key["paid"], "a0"))
        return True

    def rise(s, name, S, read=None):
        key, at = s.keys[name], s.slot(name, S)
        if key["paid"]:
            x = (s.al.get(at, 0) if read is None else read) + s.col(key, key["paid"], "a1")
            s.al[at] = min(x, s.col(key, key["paid"], "top")) if s.keeps("the ceiling") else x

    @step("via", "serial", "name", "S", "msg")
    def approve(s, via, serial, name, S, msg):
        s.need(a_local_word=via == "app")
        if name not in s.keys:
            raise Refused("held")
        s.need(the_number_of_a_word=serial > s.last.get(name, 0))
        s.last[name] = serial
        s.approved.add((name, tuple(S), msg))
        if not s.corrupt and via == "app":
            s.net.seen.taking(s.host, serial, name, s.keys[name]["life"])
        read = None if s.keeps("one act at a word") or not s.net.between else s.al.get(s.slot(name, S))
        read is None or s.net.between()      # another step runs between the read and the write
        for other in [name] if s.keeps("a word raises one integer") else s.keys:
            s.rise(other, S, read)
        return True

    def drop(s, name, entry=None):
        """A word of the caller: one entry goes with its sessions and pools, or all that is held under this pair."""
        gone = lambda st: st["name"] == name and entry in (None, (tuple(st["S"]), st["r"]))
        for sid in [x for x, st in s.runs.items() if gone(st)]:
            s.end(s.runs.pop(sid))
        s.pools = {x: p for x, p in s.pools.items() if not gone(p)}
        left = s.keys[name]["entries"] = s.keys[name]["entries"] - {entry} if entry else set()
        if not left and s.keeps("a drop erases") or left and not s.keeps("the last entry erases"):
            s.al = {at: x for at, x in s.al.items() if at[:2] != s.slot(name)[:2]}
        if not left:
            s.keys.pop(name), s.last.pop(name, None)

    def fork(s):
        child = type(s)(s.host)
        if not s.keeps("nothing from a parent"):
            child.keys, child.al, child.last = {k: dict(v, entries=set(v["entries"])) for k, v in s.keys.items()}, dict(s.al), dict(s.last)
        return child

    def end(s, st):
        if st.get("charged") and not s.keeps("nothing returns"):
            s.al[s.slot(st["name"], st["S"])] = s.al.get(s.slot(st["name"], st["S"]), 0) + st["charged"]

    @step("name", "S", "r", "B", "K?")
    def request(s, name, S, r, B, K=None):
        if name in s.keys:
            s.load(via="net", name=name, entry=(S, r))      # the entry for this set and row, on demand
        if (tuple(S), r) not in s.keys.get(name, {}).get("entries", ()) or name[1] not in S or B < 1:
            raise Refused("held")
        key = s.keys[name]
        s.need(the_caller_approves=(name, tuple(S), r, B) in s.asked, a_listed_row=r in key["desc"]["rows"])
        s.asked.discard((name, tuple(S), r, B))
        code, K = ROWS[r], s.col(key, r, "K", K)
        s.need(the_size_of_the_row=rising(S) and len(S) == code["size"] and S[-1] < code["N"])
        if key["mix"].get(r):
            s.need(the_test_at_the_start=B * K <= s.al.get(s.slot(name, S), 0))
        nonce = s.fresh()
        s.runs[nonce] = dict(nonce=nonce, name=name, S=S, r=r, B=B, K=K, row=code, at="begin", task=H("task", name[0], S, r, B), coins=s.fresh(), lay=s.col(key, r, "lay"))
        return nonce

    def state(s, sid, at):
        if s.runs.get(sid, {}).get("at") != at:
            raise Refused("order")
        return s.runs.pop(sid)

    def run(f):
        """A step of a session takes its state. A refusal ends the session."""
        @functools.wraps(f)
        def go(s, sid, **msg):
            st = s.state(sid, f.__name__)
            try:
                out = f(s, st, **msg)
            except Refused:
                s.end(st)
                raise
            if st["at"] != "ready":
                s.runs[st["sid"]] = st
            return out
        return go

    def charge(s, st, B, part):
        """(A1). It gives False if the step waits between test and charge, which it does only with the rule on one act dropped."""
        key, at = s.keys[st["name"]], s.slot(st["name"], st["S"])
        if not key["mix"].get(st["r"]):
            return True
        size = (st["B"] if s.keeps("B from the task") or B is None else B) * st["K"]
        if not st.get("tested"):
            s.need(the_test_of_the_allowance=size <= s.al.get(at, 0))
        if not s.keeps("one act") and part:
            st["tested"] = True
            return False
        if s.keeps("the charge"):
            s.al[at], st["charged"] = max(s.al.get(at, 0) - size, 0), size
        return True

    def entry(s, st):
        n, i, sid = s.net, st["name"][1], st["sid"]
        st["leaves"] = [[n.h("leaf", (sid, i, b), b * st["K"] + k, H("way", st["coins"], sid, b, k), st["kappa"]) for k in range(st["K"])] for b in range(st["B"])]
        st["half"] = [n.h("half", (sid, i, b), st["roots"][b], st["leaves"][b]) for b in range(st["B"])]
        st["call"] = [H("call", st["coins"], sid, b) for b in range(st["B"])]
        st["mine"] = [n.h("node", (sid, i, b), st["half"][b], H("call commit", sid, i, b, st["call"][b])) for b in range(st["B"])], n.h("commit", sid, i, H("secret", st["coins"], sid))
        st["at"] = "toss"
        return st["mine"]

    @step("sid", "nonces", "task?", "guess?")
    @run
    def begin(s, st, nonces, task=None, guess=None):
        key, i = s.keys[st["name"]], st["name"][1]
        s.need(the_own_nonce=len(nonces) == len(st["S"]) and nonces[st["S"].index(i)] == st["nonce"])
        sid = st["sid"] = H("sid", st["task"] if s.keeps("the own task") or task is None else task, nonces)
        rest, st["share"] = s.net.ar.tested(key["pub"], key["body"], i, st["S"], st["row"])
        st["kappa"] = H("kappa", st["name"], st["S"], st["r"])
        s.net.kappa[st["kappa"]] = rest
        st["roots"] = [s.net.h("root", (sid, i, b), H("tree", st["coins"], sid, b), guess if s.corrupt else None) for b in range(st["B"])]
        if st["row"]["form"] == "plain":
            return sid, s.entry(st)
        st["at"], st["early"] = "early", (st["roots"], s.net.h("early", sid, i, H("early", st["coins"], sid)))
        return sid, st["early"]

    def leaves(s, st, dg):
        if not s.corrupt:
            s.net.seen.first(st["name"], st["sid"], st["S"], st["r"], st["B"] * st["K"], dg)

    @step("sid", "roots", "B?", "part?")
    @run
    def early(s, st, roots, B=None, part=0):
        if len(roots) != len(st["S"]) or any(len(e[0]) != st["B"] for e in roots):
            raise Refused("form")
        s.need(the_own_roots=roots[st["S"].index(st["name"][1])] == st["early"])
        if s.keeps("the charge at the early secret") and not s.charge(st, B, part):
            return "wait"
        st["all roots"], st["at"] = roots, "listing"
        s.leaves(st, H("dg", roots))
        return H("early", st["coins"], st["sid"])

    @step("sid", "secrets")
    @run
    def listing(s, st, secrets):
        s.need(early_secrets_open=all(H("early", st["sid"], j, x) == e[1] for j, x, e in zip(st["S"], secrets, st["all roots"], strict=True)))
        if not s.corrupt:
            s.net.seen.early(st["sid"], st["all roots"], secrets, st["early"])
        st["seed"] = H("early seed", st["sid"], st["all roots"], secrets)
        return s.entry(st)

    @step("sid", "lists", "B?", "part?")
    @run
    def toss(s, st, lists, B=None, part=0):
        if len(lists) != len(st["S"]) or any(len(e[0]) != st["B"] for e in lists):
            raise Refused("form")
        s.need(the_own_entry=lists[st["S"].index(st["name"][1])] == st["mine"])
        plain = st["row"]["form"] == "plain"
        if (plain or not st.get("charged") and not s.keeps("the charge at the early secret")) and not s.charge(st, B, part):
            return "wait"
        st["lists"], st["dg"], st["at"] = lists, H("dg", st.get("seed"), lists), "link"
        if plain:
            s.leaves(st, st["dg"])
        elif not s.corrupt:
            s.net.seen.opened.setdefault((st["sid"], st["dg"]), set()).add(st["name"][1])
        return H("secret", st["coins"], st["sid"])

    @step("sid", "secrets")
    @run
    def link(s, st, secrets):
        s.need(secrets_open=all(H("commit", st["sid"], j, x) == e[1] for j, x, e in zip(st["S"], secrets, st["lists"], strict=True)))
        st["secrets"], st["toss"], st["at"] = secrets, H("toss", st["name"][0], st["r"], st["dg"], secrets), "check"
        return s.net.tag(st["name"][1], st["sid"], st["toss"])

    @step("sid", "echoes")
    @run
    def check(s, st, echoes):
        s.need(the_last_echo=list(echoes) == [s.net.tag(j, st["sid"], st["toss"]) for j in st["S"]])
        if not s.corrupt and s.took.get(st["name"]) == st["sid"]:
            raise Refused("the name of the last pool")      # specs/glaze-joined.md, section 7
        st["at"], st["blocks"], s.took[st["name"]] = "ready", {b: dict(at="commit") for b in range(st["B"])}, st["sid"]
        s.pools[st["sid"]] = st
        if not s.corrupt:
            s.net.seen.passes(st["sid"], st["dg"], st["lists"], st["secrets"], st["toss"], st["mine"])
        return True

"""Nodes of the robust form for lasting_key_blocks.py: Tables E and G, and the rows on blocks and starts of Table A.

Dealings and products are ideal. A running member gets its true points when a dealing is made, and loses them in a restart but for files. The network can shift the reply of one party by a number,
the check tells whether the recorded replies are true, and an honest party that opens a batch shows its points. Points and showings are signed.
"""
import copy

import _lasting_key as base
from _lasting_key import *

base.LEN = LEN = 40
LANES, LEVELS, ATT, KEEP, FEW = 2, 2, 8, 6, 4      # lanes, levels of a batch, attempts of a pool, heights until erasure, parts kept for one party and epoch
LAX = {"restart", "signs once", "serves", "answers once", "bar signs", "on path", "final", "child", "no mark", "sync above", "echo path", "spent", "erase", "erased", "erased steps", "sync ends", "own word"}
NEED = dict(batch=1 + 5 * ATT, M=None, mask=1)
RECORDS = {"take", "reply", "commit", "abort", "identify", "quarter", "drop", "start"}      # the kinds of Table E


def plan(kind, K): return quorum(K) if kind == "M" else NEED[kind]
def rows(kind, K): return 1 if kind == "mask" else -(-plan(kind, K) // (quorum(K) - faults(K)))
def root(reply): return H("root", reply)


def masked(n, st, w):
    """The published value is the committed share less the committed mask, which is the dealt one."""
    (val, com, mcom, d), (share, o, m, o2) = st, w
    return n.opens(com, share, o) and n.opens(mcom, m, o2) and same(val, share - m) and (not n.on("tie") or same(m, n.deals[d]["coef"][0][:1]))


class Chain(World):
    """The ideal parts: dealings, factors and verdicts of attempts, true replies and the verifier."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.deals, n.drawn, n.second, n.final, n.s1, n.s2, n.nodes = {}, {}, {}, None, None, None, []

    def header(n, b): return dict(parent=b["parent"], height=b["height"], body=H("body", b["names"], [b["record"], b["messages"]] if n.on("whole block") else ()))
    def dig(n, b): return H("block", n.header(b))
    def points(n, d, j): return value(n.deals[d]["coef"], j)

    def values(n, ds, f, at):
        """The extracted values of these dealings at a point, or at 0."""
        cols = [at(d) for d in ds]
        return vec([sum(c[r] * w for c, w in zip(cols, row)) for r in range(min(len(c) for c in cols)) for row in cauchy(max(len(ds) - f, 0), range(1, len(ds) + 1))])

    def factor(n, batch, f, k):
        """The factor of attempt k as numbers at degree f, and its verdict. Attempt 0 of a pool is rejected, attempts 1 and 2 pass."""
        if (batch, k) not in n.drawn:
            n.drawn[batch, k] = list(n.rng.integers(1, PRIME, f + 1)), {0: 0, 1: 1, 2: 1}.get(k, int(n.rng.integers(3) > 0))
        return n.drawn[batch, k]

    def at0(n, ds, f): return n.values(ds, f, lambda d: n.deals[d]["coef"][0])

    def reply(n, batch, ds, f, level):
        v = n.at0(ds, f)
        return vec([v[0] * n.factor(batch, f, k)[0][0] - v[4 + 5 * k] for k in range(level, ATT, LEVELS)])

    def vectors(n, batch, ds, K, level, v, j):
        """What the party at j shows of the products, under zeros of degree 2f that these dealings give."""
        f, key = faults(K), n.drawn.setdefault(tuple(ds), n.rng.bytes(32))
        for k in range(level, ATT, LEVELS):
            zero = [Lin(0)] + list(n.stream(key, 2 * f, "zero", k))
            n.show([v[0] * value(n.factor(batch, f, k)[0], j) - v[4 + 5 * k] + value(zero, j)] + [value(zero, i) for i, vk in enumerate(K, 1) if n.sks[vk] in n.known])

    def verifies(n, out, msg, w, z):
        c = number(msg, w)
        return w in n.second and same(z * number(out["rho"]) - out["t"][0] * c - w, -(n.second[w] + n.s2[0] * c))


def fresh_state(): return dict(taken=set(), M=None, masks={}, batches={}, pools={}, last=None, waiting=[], lanes={}, since=set(), drop=None, out=set(), failed=False, drops=0)


class Node(Machine):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.final, s.echoes, s.states, s.memo, s.hdr, s.below = set(), {}, {}, {}, {}, set()
        s.store.update(files={}, parts={}, starts=[])
        s.restart()
        net.nodes.append(s)

    def restart(s):
        if not s.keeps("stored mark"):
            s.store.pop("mark", None)
        s.mem = dict(at=s.store.get("mark", (-1, None))[0], pts={}, own={}, inbox={}, out={}, replies={}, mine={}, signed={}, sigs={}, pub={}, spent=set(), keys={}, got={}, results={})

    def keeps(s, rule):
        """A corrupt node runs the honest code until a play makes it lie, but it repeats statements and serves all values."""
        s.net.met.add(rule)
        return rule not in s.net.drop and not (s.corrupt and rule in LAX)

    def must(s, holds):
        """A step that reads a value which the party does not hold is refused."""
        if not holds:
            raise Refused("holds")

    def wipe(s):
        """The blocks are gone, as the row on starts lists none."""
        s.blocks.clear(), s.hdr.clear(), s.below.clear(), s.memo.clear(), s.states.clear(), s.echoes.clear(), s.restart()
        s.eat = 0

    def path(s, d):
        """Parent digests over the headers that the node holds, while the height falls by one."""
        if ("path", d) not in s.memo:
            out, at, strict = [], d, s.keeps("height")
            while at in s.hdr:
                out.append(at)
                p = s.hdr[at][0]
                if strict and p in s.hdr and s.hdr[p][1] + 1 != s.hdr[at][1]:
                    break
                at = p
            s.memo["path", d] = out
        return s.memo["path", d]

    def name_of(s, d):
        if ("name", d) not in s.memo:
            e = epoch(s.hdr[d][1])
            s.memo["name", d] = next((x for x in s.path(d) if epoch(s.hdr[x][1]) != e or s.hdr[x][1] == 0), None)
        return s.memo["name", d]

    def whole(s, d):
        """The node holds the bodies from the name of the epoch up to d."""
        name, way = s.name_of(d), s.path(d)
        return name is not None and (len(s.hdr) == len(s.blocks) or all(x in s.blocks for x in way[:way.index(name) + 1]))

    def learn(s, d, parent, height):
        if d not in s.hdr:
            s.hdr[d] = parent, height
            if d in s.below:      # a gap is filled
                s.memo.clear()
            s.below.add(parent)

    def mark_(s): return s.store.get("mark", (None, None))[1]
    def num(s, name):
        """The number that the height of the name gives. Without the rule it follows from the height of the mark."""
        if not s.keeps("name height") and s.mark_() and s.name_of(s.mark_()) == name:
            return epoch(s.store["mark"][0])
        return epoch(s.blocks[name]["height"] + (s.blocks[name]["height"] > 0))


    def open_(s, name): return s.num(name) > s.store.get("bar", 0)

    def members(s, name):
        """The row "name an epoch": the committee stands on the list."""
        names = s.blocks[name]["names"]
        s.must(names is not None)
        s.need(listed=names["committee"] in s.list)
        return names["committee"]

    def sign_on(s, name, kind, *fields):
        """The row "sign or tag an object that names an epoch". After the erasure it signs no record."""
        s.need(bar_signs=s.open_(name), on_path=lambda: name in s.path(s.mark_()), erased=lambda: kind not in RECORDS or not s.gone(name))
        return s.vk, s.sign(kind, name, *fields)

    @step("b", "digest?")
    def take_block(s, b, digest=None):
        d = s.net.dig(b) if digest is None or s.keeps("digest formed") else digest
        if b["parent"] is None:
            s.must(b["height"] == 0)
        elif b["parent"] not in s.blocks:      # the name of an epoch is taken on its digest
            s.must(s.keeps("lowest on digest") and b["names"] is not None and b["height"] % LEN == LEN - 1)
        s.blocks.setdefault(d, b)
        s.learn(d, b["parent"], b["height"])
        return d

    @step("parent", "height", "body")
    def take_header(s, parent, height, body):
        """A header serves walks only."""
        s.must(s.keeps("headers"))
        s.learn(d := H("block", dict(parent=parent, height=height, body=body)), parent, height)
        return d

    def state(s, d):
        """The state after block d, from the first block of its epoch on."""
        if d not in s.states:
            b, name = s.blocks[d], s.name_of(d)
            st = fresh_state() if name in (d, b["parent"]) else copy.deepcopy(s.state(b["parent"]))
            st["bad"] = False
            if b["record"] is not None:
                try:
                    st = s.apply(copy.deepcopy(st), d, name, b["record"], True)
                except (Refused, KeyError) as e:
                    s.net.refused.append((s.name, "record", e.args[0]))
                    if not s.keeps("reader checks"):
                        st = s.apply(st, d, name, b["record"], False)
                    st["bad"] = st["failed"] = True
            s.states[d] = st
        return s.states[d]

    def apply(s, st, d, name, r, test):
        K, kind = s.members(name), r["kind"]
        f, need = faults(K), s.need if test else lambda **k: None
        on = name if s.keeps("record epoch") else r["epoch"]
        need(record_epoch=r["epoch"] == name)
        count = lambda sigs, *fields: len(s.signers(K, sigs, kind, on, *fields))
        if kind == "take":
            ds = [x["d"] for x in r["items"]]
            for x in r["items"]:
                need(count_take=count(x["sigs"], x["d"], x["dealer"], x["kind"], x["drop"]) > f, dealing_drop=x["drop"] == st["drop"], taken_once=x["d"] not in st["taken"] and distinct(ds),
                     not_identified=x["dealer"] not in st["out"], kind=x["kind"] == r["use"])
            st["taken"].update(ds)
            if r["use"] == "mask":
                for x in r["items"]:
                    j = x["dealer"] if s.keeps("mask dealer") else x["masks"]
                    s.must(st["M"] is not None or not test)
                    need(one_mask=j not in st["masks"])
                    st["masks"][j] = (x["d"], s.blocks[d]["height"])
                return st
            need(distinct_dealers=distinct([x["dealer"] for x in r["items"]]), enough_dealers=(len(ds) - f) * rows(r["use"], K) >= plan(r["use"], K))
            ds = [x["d"] for x in sorted(r["items"], key=lambda x: place(K, x["dealer"]))]
            if r["use"] == "M":
                need(one_M=st["M"] is None)
                st["M"], st["masks"] = (d, ds), {}
                for p in st["pools"].values():
                    p["M"] = p["M"] or ((p["drops"] == st["drops"] or not s.keeps("drop ends a pool")) and st["M"])
            else:
                st["batches"][d] = dict(ds=ds, dealers={x["dealer"] for x in r["items"]}, roots={}, end=None)
        elif kind in ("reply", "commit", "abort"):
            B = st["batches"][r["batch"]]
            need(ends_once=B["end"] is None)
            if kind == "reply":
                need(count_reply=count(r["sigs"], r["batch"], r["level"], r["root"]) > 2 * f, next_level=r["level"] == len(B["roots"]) < LEVELS)
                B["roots"][r["level"]] = r["root"]
            elif kind == "abort":
                need(count_abort=count(r["sigs"], r["batch"]) > f)
                B["end"] = "abort"
            else:
                need(count_commit=count(r["sigs"], r["batch"]) > 2 * f, last_level=len(B["roots"]) == LEVELS)
                B["end"] = "commit"
                st["pools"][r["batch"]] = dict(before=st["last"], M=st["M"], drops=st["drops"])
                st["last"] = r["batch"]
                st["waiting"] += [(r["batch"], q) for q in range(4)]
        elif kind == "identify":
            need(count_identify=count(r["sigs"], r["party"]) > f)
            st["out"].add(r["party"])
            for B in st["batches"].values():
                B["end"] = B["end"] or ("void" if r["party"] in B["dealers"] else None)
        elif kind == "quarter":
            hs = [h for vk, h, sig in r["sigs"] if s.signers(K, [(vk, sig)], kind, on, r["lane"], r["last"], h)]
            given = st["lanes"].setdefault(r["lane"], [])
            need(count_quarter=len(hs) == len(r["sigs"]) == 2 * f + 1 and distinct([x[0] for x in r["sigs"]]), lane_heights=all(h % LANES == r["lane"] and epoch(h) == s.num(name) for h in hs),
                 last_quarter=r["last"] == (given[-1][0] if given else None))
            s.must(st["waiting"] or not test)
            q = st["waiting"][0] if s.keeps("quarter formed") else tuple(r["quarter"])
            st["waiting"] = [x for x in st["waiting"] if x != q]
            st["since"].add(r["lane"])
            given.append((q, sorted(h for _, h, _ in r["sigs"])[len(r["sigs"]) // 2]))
        elif kind == "drop":
            need(count_drop=count(r["sigs"], r["before"]) > 2 * f, last_drop=r["before"] == st["drop"])
            st.update(drop=d, M=None, masks={}, waiting=[], since=set(), last=None, drops=st["drops"] + 1)
            for B in st["batches"].values():
                B["end"] = B["end"] or "void"
        else:
            need(start_signed=kind == "start" and count([r["sig"]], r["nonce"], r["hashes"]) == 1)
        return st

    @step("d")
    def mark(s, d):
        b, old = s.blocks[d], s.mark_()
        s.must(old is not None)
        s.need(final=d in s.final, child=b["parent"] == old, height=b["parent"] != old or old in s.path(d)[:2])
        s.must(s.whole(d))
        return s.set_mark(d)

    @step("d")
    def new_mark(s, d):
        s.must(s.whole(d))
        s.need(no_mark=s.mark_() is None, final=d in s.final, new_mark=epoch(s.blocks[d]["height"]) > s.store.get("bar", 0))
        return s.set_mark(d) + s.passed()

    def set_mark(s, d):
        st = s.state(d)
        s.need(mark_checks=not st["bad"], none_failed=not st["failed"])
        s.store["mark"] = (s.blocks[d]["height"], d)
        s.erase()
        return s.echo(d)

    def lasts(s):
        way = s.path(s.mark_())
        return [y for x, y in zip(way, way[1:]) if y == s.name_of(x) and s.hdr[y][1] > 0]

    def passed(s): return [e for y in s.lasts() for e in s.echo(y)] if s.keeps("echo passed") else []

    @step("d")
    def echo_again(s, d):
        """The mark, or the last block of an epoch on the path to it, also after a restart."""
        s.need(echo_path=d == s.mark_() or d in s.lasts())
        s.must(d == s.mark_() or d not in s.lasts() or s.keeps("echo passed"))
        return s.echo(d)

    def echo(s, d):
        name, h = s.name_of(d), s.hdr[d][1]
        names = s.blocks[name]["names"] if name in s.blocks else None
        if names is None or s.keeps("echo member") and s.vk not in names["committee"] or s.keeps("bar echoes") and not s.open_(name):
            return []
        return [dict(d=d, vk=s.vk, sig=s.sign("echo", name, h, d))]

    @step("d", "word", "state?")
    def sync(s, d, word, state=None):
        """word is the end of the link on which the order came."""
        old, way = s.mark_(), s.path(d)
        s.must(old is not None and s.whole(d))
        s.need(own_word=word == "node", final=d in s.final, sync_above=s.blocks[d]["height"] > s.store["mark"][0])
        if old not in way and s.keeps("descends"):
            s.store["bar"] = epoch((s.store.pop("mark") if s.keeps("bar removes the mark") else s.store["mark"])[0])
            if s.keeps("bar deletes"):
                s.store["files"] = {}
            s.restart()
            return []
        s.need(sync_checks=lambda: not s.state(d)["failed"])
        if state is not None and not s.keeps("own state"):
            s.states[d] = state
        s.store["mark"] = (s.blocks[d]["height"], d)
        s.erase()
        if s.keeps("sync ends"):
            s.restart()
        return s.echo(d) + s.passed()

    @step("d", "vk", "sig")
    def hear_echo(s, d, vk, sig): s.echoes.setdefault(d, []).append((vk, sig))

    def is_read(s, d):
        """T members of the epoch of d have echoed it or a descendant in this epoch."""
        name, who = s.name_of(d), []
        K = s.members(name)
        if not s.keeps("echoes"):
            return True
        for x, sigs in s.echoes.items():
            if x in s.hdr and d in s.path(x) and (s.name_of(x) == name or not s.keeps("echo epoch")):
                L = K if s.keeps("echo of members") else tuple(vk for vk, _ in sigs)
                who += s.signers(L, sigs, "echo", s.name_of(x), s.hdr[x][1], x)
        return len(set(who) if s.keeps("distinct") else who) >= quorum(K)

    def heads(s):
        """For each epoch the newest read block."""
        key = ("heads", s.mark_(), len(s.blocks), len(s.hdr), sum(map(len, s.echoes.values())))
        if key in s.memo:
            return s.memo[key]
        out = s.memo[key] = {}
        for d in s.path(s.mark_()) if s.keeps("own path") else sorted(s.blocks, key=lambda x: -len(s.path(x))):
            name = s.name_of(d)
            try:
                if name not in out and s.whole(d) and s.is_read(d):
                    out[name] = d
            except Refused as e:
                s.net.refused.append((s.name, "read", e.args[0]))
        return out

    def erase(s):
        """Working points, files and parts go a fixed number of heights after the end of their epoch, with the notes on what the process signed in it."""
        if s.keeps("erase"):
            for box in (s.mem["pts"], s.mem["own"], s.mem["keys"], s.mem["signed"], s.store["files"], s.store["parts"]):
                for k in [k for k in box if s.gone(k[0])]:
                    del box[k]

    def gone(s, name): return s.store["mark"][0] >= s.num(name) * LEN - 1 + KEEP

    def over(s, name):
        """The mark shows the erasure. With no mark in store the bar shows it."""
        return s.gone(name) if s.mark_() else not s.open_(name)

    def live(s, name):
        """After the erasure it takes no step of Tables F and G."""
        s.need(erased_steps=lambda: not s.over(name))

    def deal(s, name, kind, coef=None, bad=False):
        """A dealing with its header. A cheater may pick the polynomials, or deal falsely."""
        s.live(name)
        K = s.blocks[name]["names"]["committee"]
        coef = coef or [s.draw(rows(kind, K), "row") for _ in range(faults(K) + 1)]
        m, o, seed = coef[0][:1], s.fresh(), s.fresh()
        top = s.heads().get(name)
        head = dict(epoch=name, dealer=s.vk, kind=kind, drop=s.state(top)["drop"] if top else None, com=s.net.commit(m, o) if kind == "mask" else None, nonce=s.fresh())
        d = H("dealing", head)
        taken = s.state(top)["taken"] if top else ()
        held = {x["slot"] for y, x in s.net.deals.items() if (x["epoch"], x["dealer"], x["kind"]) == (name, s.vk, kind) and y not in taken}
        s.net.deals[d] = dict(head, coef=coef, bad=bad, slot=min(set(range(len(held) + 1)) - held))      # the least place that no untaken dealing of this dealer holds
        s.net.show([s.net.points(d, j) for j, vk in enumerate(K, 1) if s.net.sks[vk] in s.net.known])
        for x in s.net.nodes:
            if x.vk in K and not x.corrupt and name in x.blocks and not (x.keeps("erased steps") and x.over(name)):
                x.keep(name, ("pts", d), s.net.points(d, place(K, x.vk)))
        if kind == "mask":
            s.keep(name, ("own", d), dict(m=m, o=o, seed=seed))
        return s.net.show(d)

    def keep(s, name, what, body):
        """Memory, and a file under the key of this start."""
        s.mem["own" if what[0] == "own" else "pts"][name, what] = body
        if key := s.mem["keys"].get((name,)):
            forms, nonce = body["m"] if what[0] == "own" else body, s.fresh() if s.keeps("fresh pad") else b""
            rest = (xor(body["seed"], s.net.F(key, "s", what)), xor(body["o"], s.net.F(key, "o", what))) if what[0] == "own" else ()
            [s.net.rule((key, x), y) for x, y in zip(rest, (body["seed"], body["o"]) if rest else ())]
            box = forms + s.net.stream(key, len(forms), "pad", H("public", nonce))
            s.store["files"][name, what] = dict(box=box, nonce=H("public", nonce), rest=rest, tag=s.tag(key, name, what, box))

    def dealt(s, what): return what[0] == "pts" and s.net.deals[what[1]]["dealer"] == s.vk

    def tag(s, key, name, what, box):
        """The names hold the epoch and the object. Without the rule on own dealings they hold kind and slot in place of the digest."""
        if s.dealt(what) and not s.net.on("own digest"):
            what = "pts", s.net.deals[what[1]]["kind"], s.net.deals[what[1]]["slot"]
        return H("tag", key, (name, what) if s.net.on("file tag") else (), box)

    @step("name", "d", "dealer?", "kind?", "drop?")
    def vouch(s, name, d, **copy_):
        """It signs that a dealing is finished, with dealer, kind and drop from the header."""
        h = s.net.deals[d]
        s.need(member=lambda: s.vk in s.members(name), header_epoch=h["epoch"] == name)
        s.live(name)
        return s.sign_on(name, "take", d, *[h[k] if s.keeps("reads " + k) and not s.corrupt else copy_.get(k, h[k]) for k in ("dealer", "kind", "drop")])

    def points(s, name, d, height):
        """Points of a dealing that a read record at this height took, by its digest. Without the rule a restarted process gets older points back, as a late party would."""
        at = s.net.deals[d]["epoch"], ("pts", d)
        if at not in s.mem["pts"]:
            s.need(serves=height > s.mem["at"])
            s.live(at[0])
            s.must(s.corrupt or height <= s.mem["at"])
            s.keep(*at, s.net.points(d, place(s.members(name), s.vk)))
        return s.mem["pts"][at]

    def vals(s, name, rec, ds):
        s.must(not any(s.net.deals[d]["bad"] for d in ds))
        return s.net.values(ds, faults(s.members(name)), lambda d: s.points(name, d, s.blocks[rec]["height"]))

    def head(s, name):
        s.must(name in (h := s.heads()))
        return h[name]

    def batch(s, name, b):
        st = s.state(s.head(name))
        s.must(b in st["batches"])
        return st["batches"][b]

    def once(s, name, kind, obj, *fields):
        """A process signs each statement once, and nothing on a batch that began at or below the mark of its start."""
        s.need(restart=obj not in s.blocks or s.blocks[obj]["height"] > s.mem["at"], signs_once=s.mem["signed"].setdefault((name, kind, obj, fields[:1] if kind == "reply" else ()), fields) == fields)
        return s.sign_on(name, kind, *([obj] if kind != "result" else []), *fields)

    @step("name", "batch", "level", "shift")
    def own_reply(s, name, batch, level, shift):
        """The reply that collectors give this party. It signs the root."""
        B = s.batch(name, batch)
        s.live(name)
        K = s.members(name)
        s.net.vectors(batch, B["ds"], K, level, s.vals(name, batch, B["ds"]), place(K, s.vk))
        reply = s.net.reply(batch, B["ds"], faults(s.members(name)), level) + shift
        s.mem["mine"][batch, level] = s.mem["replies"][root(reply)] = reply
        s.keep(name, ("reply", batch, level), reply)
        return s.once(name, "reply", batch, level, root(reply))

    @step("reply")
    def hear_reply(s, reply): s.mem["replies"][root(reply)] = reply

    @step("name", "batch")
    def verdict(s, name, batch):
        """It signs the abort if its own reply is off or the check fails, and else the commit."""
        B = s.batch(name, batch)
        s.live(name)
        off = any(root(s.mem["mine"][batch, l]) != r for l, r in B["roots"].items() if (batch, l) in s.mem["mine"])
        s.need(all_levels=off or len(B["roots"]) == LEVELS)
        kind = "abort" if off or any(r != root(s.net.reply(batch, B["ds"], faults(s.members(name)), l)) for l, r in B["roots"].items()) else "commit"
        if kind == "abort" and not s.keeps("read abort"):
            s.net.show([s.points(name, d, s.blocks[batch]["height"]) for d in B["ds"]])
        return kind, s.once(name, kind, batch)

    @step("name", "batch", "pick")
    def collect(s, name, batch, pick):
        """A result names the lists that came first, which the network picks."""
        s.batch(name, batch)
        s.live(name)
        return dict(vk=s.vk, pick=pick, sig=s.once(name, "result", batch, batch, pick)[1])

    @step("name", "party", "batch?", "results?", "d?")
    def accuse(s, name, party, batch=None, results=(), d=None):
        """It signs a finding on a false dealing, or on two results of one signer."""
        s.live(name)
        two = len({r["pick"] for r in results if s.valid(party, r["sig"], "result", name, batch, r["pick"])}) > 1
        s.need(finding=two or d is not None and s.net.deals[d]["bad"] and s.net.deals[d]["dealer"] == party)
        return s.sign_on(name, "identify", party)

    @step("name")
    def want_drop(s, name): return s.sign_on(name, "drop", s.state(s.head(name))["drop"])

    @step("name", "lane")
    def want_quarter(s, name, lane):
        st = s.state(s.head(name))
        given = st["lanes"].get(lane)
        last, first = given[-1][0] if given else None, (s.num(name) - 1) * LEN
        s.need(spent=last is None or last in s.mem["spent"] or lane not in st["since"] and s.keeps("drop frees lanes"))
        h = next(h for h in range(first, first + 2 * LEN) if h % LANES == lane and h not in s.mem["sigs"])
        h = s.mem["signed"].setdefault((name, "quarter", lane, last), h)
        return s.vk, h, s.sign_on(name, "quarter", lane, last, h)[1]

    def message(s, head, h):
        """The read block at height h, on the path to the head."""
        for name, top in s.heads().items():
            for d in s.path(top):
                if s.hdr[d][1] == h and s.name_of(d) == name and (name == s.name_of(head) or not s.keeps("this epoch")):
                    return epoch(h), h, d

    def output(s, name, hint=None):
        K, names = s.members(name), s.blocks[name if s.keeps("epoch of the output") else s.name_of(s.mark_())]["names"]
        held = s.store.get("outputs", {}).get(names["force"] if hint is None or s.keeps("in force") else hint)
        s.must(held is not None)
        s.need(not_first=not held["out"]["first"], holders=held["out"]["parties"] == K)
        return held

    @step("name", "h", "w", "z")
    def take_signature(s, name, h, w, z):
        msg = s.message(s.head(name), h)
        s.must(msg is not None)
        s.live(name)
        s.need(verify=s.net.verifies(s.output(name)["out"], msg, w, z))
        s.mem["sigs"][h] = (w, z)

    def cover(s, what):
        """The part of a name that the signature covers."""
        rule = dict(mask="mask name", publish="mask name", link="link name").get(what[0], "attempt name")
        return what if s.net.on(rule) else what[:2 if what[0] in ("mask", "publish") else 1]

    def send(s, name, what, body):
        if (name, what) in s.mem["out"] and (same(s.mem["out"][name, what]["body"], body) or s.keeps("answers once")):
            return
        m = dict(name=name, what=what, vk=s.vk, body=body, sig=s.sign_on(name, "point", s.cover(what), body)[1])
        s.mem["out"][name, what] = s.net.show(m)
        s.mem["inbox"].setdefault((name, what), {})[s.vk] = body
        s.new.append(m)

    @step("name", "what", "vk", "body", "sig")
    def hear(s, name, what, vk, body, sig):
        s.need(sender=vk in s.members(name) and s.valid(vk, sig, "point", name, s.cover(what), body))
        s.live(name)
        if what[0] == "publish":
            return s.published(name, what, vk, body)
        s.mem["inbox"].setdefault((name, what), {}).setdefault(vk, body)

    def opened(s, name, what):
        K = s.members(name)
        if (name, what) not in s.mem["got"]:
            pts = {place(K, vk): b for vk, b in s.mem["inbox"].get((name, what), {}).items()}
            fit = decode(pts, faults(K), None if s.keeps("decode") else faults(K) + 1) if len(pts) > (2 * faults(K) if s.keeps("decode") else faults(K)) else None
            if fit is None:
                return None
            s.mem["got"][name, what] = read(fit)
        return s.mem["got"][name, what]

    def published(s, name, what, vk, body):
        st, out = s.state(s.head(name)), s.output(name, body.get("out"))["out"]
        s.must(st["M"] is not None and what[1] in st["masks"])
        d = st["masks"][what[1]][0]
        s.need(publisher=what[1] == vk, recorded_mask=what[2:] == (d, st["M"][0]))
        post_holds(s, out, what[1], body["post"], signed=True)
        s.need(proof=s.net.holds(masked, (body["val"], body["post"]["com"], s.net.deals[d]["com"], d), body["proof"]))
        s.mem["pub"].setdefault((name, st["M"][0]), {}).setdefault(what[1], (d, body["val"]))

    def shift(s, name, M):
        """The key less M(0), from T published values."""
        K, pts = s.members(name), {}
        if (name, "shift", M) not in s.mem["got"]:
            for vk, (d, val) in s.mem["pub"].get((name, M), {}).items():
                if (x := s.opened(name, ("mask", vk, d, M))) is not None:
                    pts[place(K, vk)] = val - x
            if len(pts) < (quorum(K) if s.keeps("T values") else faults(K) + 1):
                return None
            s.mem["got"][name, "shift", M] = read(dict(list(pts.items())[:quorum(K)]))[0]
        return s.mem["got"][name, "shift", M]

    @step("out?", "rho?", "lanes?", "hold?")
    def act(s, out=None, rho=None, lanes=range(LANES), hold=None):
        """All steps that follow from the record. The network may hold lanes or one pool back, and may bring copies of an output's name or of rho."""
        s.new = []
        for name, top in s.heads().items():
            if s.keeps("erased steps") and s.over(name):
                continue
            st = s.state(top)
            jobs = [(s.opening, b) for b, B in st["batches"].items() if B["end"] == "abort"] + [(s.keystep, out)] + [(s.link, b) for b in st["batches"]]
            for job, x in jobs + [(s.lane, (q, h, out, rho)) for l in lanes for q, h in st["lanes"].get(l, []) if q[0] != hold]:
                try:
                    if s.vk in s.members(name):
                        job(name, top, st, x)
                except (Refused, KeyError) as e:
                    if (s.name, "act", e.args[0]) not in s.net.refused:
                        s.net.refused.append((s.name, "act", e.args[0]))
        return s.new

    def opening(s, name, top, st, batch): s.net.show([s.points(name, d, s.blocks[batch]["height"]) for d in st["batches"][batch]["ds"]])
    def poly(s, name, M): return s.vals(name, *M)[:quorum(s.members(name))]

    def keystep(s, name, top, st, hint):
        held, K = s.output(name, hint), s.members(name)
        if st["M"] is None:
            return
        s.need(key_step_on_commit=bool(st["pools"]))
        for vk, (d, h) in st["masks"].items():
            s.send(name, ("mask", vk, d, st["M"][0]), vec([value(s.poly(name, st["M"]), place(K, vk))]) - s.points(name, d, h)[:1])
        d = st["masks"][s.vk][0]
        own, post = s.mem["own"][name, ("own", d)], held["post"]
        share, o = held["share"], held["opening"]
        if not s.corrupt and not s.keeps("one post") and "post" not in s.mem:
            o = s.fresh()
            s.mem["post"] = dict(post, com=s.net.commit(share, o)), o
            s.mem["post"][0]["proof"] = s.net.prove(follows, (s.mem["post"][0]["com"], post["vals"]), (share, o, [s.net.coms[post["vals"]["coms"][0]]]))
            s.mem["post"] = sealed(s, held["out"], s.mem["post"][0]), o
        post, o = s.mem.get("post", (post, o))
        val = share - own["m"]
        st_ = (val, post["com"], s.net.deals[d]["com"], d)
        proof = s.net.prove(masked, st_, (share, o, own["m"], own["o"]), H(own["seed"], st_) if s.keeps("coins") else own["seed"])
        body = dict(val=val, post=post, proof=proof, out=H("output", held["out"]))
        s.send(name, ("publish", s.vk, d, st["M"][0]), body)
        s.published(name, ("publish", s.vk, d, st["M"][0]), s.vk, body)

    def link(s, name, top, st, b):
        p = st["pools"].get(b) or dict(before=st["last"], M=st["M"])
        if st["batches"][b]["end"] is None:
            s.need(link_on_commit=False)
        elif b not in st["pools"]:
            return
        s.output(name)
        other = s.vals(name, p["before"], st["batches"][p["before"]]["ds"])[0] if p["before"] else s.poly(name, p["M"] or st["none"])[0]
        s.send(name, ("link", b, p["before"] or p["M"][0]), vec([s.vals(name, b, st["batches"][b]["ds"])[0] - other]))

    def less(s, name, st, b):
        """The key less the mask of pool b, and the key less M(0)."""
        p = st["pools"][b]
        x = s.opened(name, ("link", b, p["before"] or p["M"][0]))
        a, z = s.less(name, st, p["before"]) if p["before"] else [s.shift(name, p["M"][0])] * 2
        s.must(x is not None and a is not None)
        return a - x[0], z

    def lane(s, name, top, st, job):
        (pool, q), h, hint, rho = job
        out, K, B, n = s.output(name, hint)["out"], s.members(name), st["batches"][pool], s.net
        a = number(out["rho"] if rho is None or s.keeps("own matrix") else rho)
        v, (sr, sm), f, j = s.vals(name, pool, B["ds"]), s.less(name, st, pool), faults(K), place(K, s.vk)
        true, M0 = n.at0(B["ds"], f), s.poly(name, st["pools"][pool]["M"])[0]
        lane, own = (name, h % LANES), s.keeps("quarter height")
        at, bound = s.mem.setdefault("lanes", {}), s.mem.setdefault("bound", {})      # without the rule a lane has one height, which each record sets and each signature moves
        for x, first in [] if own else st["lanes"][lane[1]]:
            if x not in bound:
                bound[x], at[lane] = True, first
        for k in range(q * ATT // 4, (q + 1) * ATT // 4):
            if not own:
                if ("done", pool, k) in bound:
                    continue
                h = bound.setdefault(("height", pool, k), at[lane])
            while not s.keeps("own outcomes") and h in s.mem["sigs"] and (name, ("z", pool, k)) not in s.mem["out"]:
                h += LANES
            msg = s.message(top, h)
            if msg is None:
                return
            y1, y2, rv, l, cover = v[1 + 5 * k:6 + 5 * k]
            n.second[true[1 + 5 * k] * number(out["rho"]) + true[2 + 5 * k]] = true[2 + 5 * k]
            s.send(name, ("w", pool, k), vec([y1 * a + y2]))
            if (w := s.opened(name, ("w", pool, k))) is None:
                return
            s.send(name, ("show", pool, k), H(msg, w))
            if s.keeps("showings") and list(s.mem["inbox"][name, ("show", pool, k)].values()).count(H(msg, w)) < quorum(K):
                return
            c, (x, b) = number(msg, w[0]), n.factor(pool, f, k)
            reply = s.mem["replies"][B["roots"][k % LEVELS]] if s.keeps("recorded reply") or (pool, k % LEVELS) not in s.mem["mine"] else s.mem["mine"][pool, k % LEVELS]
            if not s.corrupt and not (same(reply, n.reply(pool, B["ds"], f, k % LEVELS)) and same(sr, n.s1[0] - true[0])):
                n.bad.add("false test")
            s.send(name, ("v", pool, k), vec([(reply[k // LEVELS] + l + sr * value(x, j)) * c + rv]))
            if s.opened(name, ("v", pool, k)) is None:
                return
            s.send(name, ("b", pool, k), vec([cover - true[5 + 5 * k] + b]))
            if (got := s.opened(name, ("b", pool, k))) is None:
                return
            if got[0] == 1 or not s.keeps("z after b"):
                if not s.corrupt:
                    n.bad.update(["rejected"] * (b == 0) + ["not final"] * (n.final is not None and msg[2] not in n.final))
                    n.show(true[2 + 5 * k] + n.s2[0] * c)
                s.send(name, ("z", pool, k), vec([y1 + (sm + M0) * c]))
                if (z := s.opened(name, ("z", pool, k))) is None:
                    return
                if n.verifies(out, msg, w[0], z[0]):
                    s.mem["sigs"][h], h = (w[0], z[0]), h + LANES
                    at[lane] = max(at.get(lane, 0), h)
            bound["done", pool, k] = True
        s.mem["spent"].add((pool, q))

    @step("name")
    def start(s, name):
        """A fresh file key at degree T - 1. It gives the record of the start and one private part for each member."""
        K = s.members(name)
        s.live(name)
        coef = s.draw(quorum(K), "file key")
        parts, nonce = {vk: value(coef, place(K, vk)) for vk in K}, s.fresh()
        r = dict(kind="start", epoch=name, nonce=nonce, hashes=[H("part", parts[vk]) for vk in K])
        r["sig"] = s.sign_on(name, "start", nonce, r["hashes"])
        s.mem["keys"][(name,)], s.mem["start"] = s.net.keyof(coef[0], "file"), H("start", r)
        s.store["starts"].append(r)
        if s.keeps("own part"):
            s.store["parts"][name, H("start", r)] = (s.vk, parts[s.vk])
        return r, parts

    @step("r", "part", "sender")
    def keep_part(s, r, part, sender):
        """sender is the end of a private channel."""
        K = s.members(r["epoch"])
        s.live(r["epoch"])
        s.need(part_start=r["sig"][0] == sender and s.valid(sender, r["sig"][1], "start", r["epoch"], r["nonce"], r["hashes"]), part_kept=H("part", part) == r["hashes"][place(K, s.vk) - 1],
               few_parts=sum(k[0] == r["epoch"] and x[0] == sender for k, x in s.store["parts"].items()) < FEW)
        s.store["parts"][r["epoch"], H("start", r)] = (sender, part)

    def ask(s, name, old):
        s.live(name)
        return dict(name=name, old=old, asker=s.vk, now=s.mem["start"], sig=s.sign_on(name, "ask", old, s.mem["start"])[1])

    @step("name", "old", "asker", "now", "sig")
    def give_part(s, name, old, asker, now, sig):
        """The part travels on a private channel to the asker."""
        s.must((name, old) in s.store["parts"])
        s.live(name)
        owner, part = s.store["parts"][name, old]
        s.need(asker=asker == owner and s.valid(asker, sig, "ask", name, old, now))
        return part

    @step("r", "parts")
    def rejoin(s, r, parts):
        name = r["epoch"]
        s.need(own_start=s.valid(s.vk, r["sig"][1], "start", name, r["nonce"], r["hashes"]), bar_rejoins=s.open_(name), start_on_path=name in s.path(s.mark_()))
        s.live(name)
        K = s.members(name)
        good = {place(K, vk): x for vk, x in parts if not s.keeps("part hash") or H("part", x) == r["hashes"][place(K, vk) - 1]}
        s.need(T_parts=len(good) >= quorum(K))
        key, st = s.net.keyof(read(dict(list(good.items())[:quorum(K)])), "file"), s.state(s.head(name))
        loaded = 0
        for (on, what), x in list(s.store["files"].items()):
            if on != name or x["tag"] != s.tag(key, on, what, x["box"]):
                continue
            body = x["box"] - s.net.stream(key, len(x["box"]), "pad", x["nonce"])
            if what[0] == "pts" and (s.dealt(what) or same(body, s.net.points(what[1], place(K, s.vk))) or not s.keeps("file test")):
                s.keep(name, what, body)
            elif what[0] == "own":
                seed, o = xor(x["rest"][0], s.net.F(key, "s", what)), xor(x["rest"][1], s.net.F(key, "o", what))
                if s.net.opens(s.net.deals[what[1]]["com"], body, o) or not s.keeps("file test"):
                    s.keep(name, what, dict(m=body, o=o, seed=seed))
            elif what[0] == "reply":
                s.mem["replies"][root(body)] = body
                if root(body) == st["batches"].get(what[1], dict(roots={}))["roots"].get(what[2]) or not s.keeps("file test"):
                    s.mem["mine"][what[1:]] = body
                    s.keep(name, what, body)
            loaded += 1
        return loaded


class Run:
    """A chain with one committee K that holds the key. C is corrupt, X holds f + 1 honest nodes and Y the other f. f honest shares are revealed."""

    def __init__(r, net, N, files=True, first=None, extra=0, spare=(), final=True):
        f = (N - 1) // 3
        r.net, r.f, r.log, r.elog, r.replies, r.fin, r.high = net, f, [], [], [], final, {}
        r.ms = machines(net, N, set(range(2, 2 * f + 1, 2)), Node)
        r.more = [machines(net, N, set(range(1, f + 1)), Node, "k%d-" % i) for i in range(extra)]
        r.C, good = [m for m in r.ms if m.corrupt], [m for m in r.ms if not m.corrupt]
        r.good, r.X, r.Y, r.K = good, good[:f + 1], good[f + 1:], committee(r.ms)
        r.out, r.posts, net.s1, net.s2 = born(net, r.ms, {place(r.K, m.vk) for m in r.Y})
        r.nodes = r.ms + sum(r.more, [])
        for m in r.nodes:
            m.list = [r.K] + [committee(x) for x in r.more] + [K(r) for K in spare]
        r.tip = r.name = r.add(None, parent=False, names=r.names(first(r) if first else None))
        if files:
            [r.start(m) for m in r.ms]

    def names(r, K=None, force=None): return dict(committee=K or r.K, newcomers=r.K, force=force or H("output", r.out))

    def add(r, record=None, parent=None, to=None, hear=None, names=None, height=None, claim=None, alone=False):
        """A block that all fetch, that the nodes in to mark, and whose echoes reach the nodes in hear."""
        parent = r.tip if parent is None else parent or None
        h = height if height is not None else 0 if parent is None else r.high.get(parent, 0) + 1
        b = block(parent, h, names or (r.names() if h % LEN == LEN - 1 else None), record)
        d = claim or r.net.dig(b)
        r.high[d] = h
        for m in to if alone else r.nodes:
            m.take_block(b=b, digest=d)
        for m in r.nodes if to is None else to:
            if r.fin:
                m.final.add(d)
            r.elog += ((m.mark if m.mark_() else m.new_mark)(d=d) or []) if d in m.blocks else []
        r.echo(r.nodes if hear is None and to is None else to if hear is None else hear)
        if to is None:
            r.tip = d
        return d

    def echo(r, who):
        for m in who:
            for e in r.elog[getattr(m, "eat", 0):]:
                m.hear_echo(**e)
            m.eat = len(r.elog)

    def jump(r, m, d, word="node", **k):
        """A sync to a final block, and a new mark there if the node holds none, also after a bar."""
        m.final.add(d)
        r.elog += (m.sync(d=d, word=word, **k) if m.mark_() else None) or []
        r.elog += (m.new_mark(d=d) if not m.mark_() else None) or []

    def back(r):
        """The chain goes on from the last block that honest nodes marked, as after a proposal that voters refuse."""
        r.tip = r.X[-1].mark_()

    def drop(r, who=None): return r.add(r.rec("drop", [m.want_drop(name=r.name) for m in who or r.good], before=r.st(r.X[-1])["drop"]))

    def signed(r, m, heights):
        """Valid signatures on these heights, which stand for those of earlier pools."""
        n = r.net
        for h in heights:
            y1, y2 = n.stream(n.rng.bytes(32), 2)
            msg, w = m.message(m.head(r.name), h), y1 * number(r.out["rho"]) + y2
            n.second[w] = y2
            n.show([w, y2 + n.s2[0] * number(msg, w)])
            m.take_signature(name=r.name, h=h, w=w, z=n.show(y1 + n.s1[0] * number(msg, w)))

    def fill(r, height, parent=None, **k):
        d = parent or r.tip
        while r.high[d] < height:
            d = r.add(None, d, **k)
        return d

    def start(r, m, name=None):
        rec, parts = m.start(name=name or r.name) or (None, {})
        for o in r.ms:
            if o is not m and rec and o.vk in parts:
                o.keep_part(r=rec, part=r.net.show(parts[o.vk]) if o.corrupt else parts[o.vk], sender=m.vk)
        return rec

    def rejoin(r, m, name=None, lie=False, old=None, quiet=False):
        """A restart, and then T parts of the earlier key."""
        name = name or r.name
        old = old or [x for x in m.store["starts"] if x["epoch"] == name][-1]
        m.restart()
        if r.start(m, name) is None:
            return None
        q = m.ask(name, H("start", old))
        got = [(o.vk, o.give_part(**q) if o is not m else m.store["parts"][name, q["old"]][1]) for o in r.C * (not quiet) + r.good if (name, q["old"]) in o.store["parts"]]
        got = [(vk, x + 1 if lie and r.net.sks[vk] in r.net.known else x) for vk, x in got if x is not None]
        return m.rejoin(r=old, parts=got)

    def spin(r, who=None, keep=lambda m, x: True, **hints):
        """These nodes act and hear all public messages, old ones too, until nothing is new."""
        who = who or r.ms
        while True:
            for m in who:
                [m.hear_reply(reply=x) for x in r.replies if root(x) not in m.mem["replies"]]
                seen = m.mem.setdefault("seen", set())
                for i, x in enumerate(r.log):
                    if i not in seen and x["vk"] != m.vk and keep(m, x) and x["name"] in m.blocks and x["name"] in m.heads():
                        n0 = len(r.net.refused)
                        m.hear(**x)
                        if len(r.net.refused) == n0 or r.net.refused[-1][2] not in ("holds", "recorded mask"):
                            seen.add(i)
            new = sum((m.act(**hints) or [] for m in who), [])
            r.log += new
            if not new:
                return

    def rec(r, kind, sigs, name=None, **fields): return dict(kind=kind, epoch=name or r.name, sigs=[x for x in sigs if x], **fields)

    def item(r, d, who=None, name=None, **lie):
        h = r.net.deals[d]
        sigs = [m.vouch(name=name or r.name, d=d, **lie) for m in who or r.C + r.X[:1]]
        return dict(d=d, dealer=h["dealer"], kind=h["kind"], drop=h["drop"], masks=h["dealer"], sigs=[x for x in sigs if x]) | lie

    def take(r, use, ds, name=None, **k): return r.add(dict(kind="take", epoch=name or r.name, use=use, items=[r.item(d, name=name) if isinstance(d, bytes) else d for d in ds]), **k)
    def deals(r, kind, who=None, name=None): return [m.deal(name or r.name, kind) for m in who or r.C + r.X]

    def masks(r, name=None, **k):
        M = r.take("M", r.deals("M", name=name), name, **k)
        return M, r.take("mask", r.deals("mask", r.ms, name), name, **(k | dict(parent=M) if k else {}))

    def roots(r, b, level, who=None, shift=lambda m: 0, name=None):
        """The signatures on the own replies, by root."""
        out = {}
        for m in who or r.ms:
            if sig := m.own_reply(name=name or r.name, batch=b, level=level, shift=shift(m)):
                r.replies.append(x := m.mem["mine"][b, level])
                out.setdefault(root(x), []).append(sig)
        return out

    def fixed(r, ds=None, shift=lambda m: 0, name=None, **k):
        """A batch with all its levels fixed."""
        d = b = r.take("batch", ds or r.deals("batch", name=name), name, **k)
        for level in range(LEVELS):
            got = r.roots(b, level, k.get("to"), shift, name)
            best = max(got, key=lambda x: len(got[x]), default=None)
            d = r.add(r.rec("reply", got.get(best, []), name, batch=b, level=level, root=best), **(k | dict(parent=d) if k else {}))
        r.last = d
        return b

    def verdicts(r, b, who=None, name=None):
        got = [m.verdict(name=name or r.name, batch=b) for m in who or r.good]
        return {kind: r.rec(kind, [g[1] for g in got if g and g[0] == kind] + r.false(kind, b, name=name), name, batch=b) for kind in ("commit", "abort")}

    def false(r, kind, *fields, name=None): return [c.sign_on(name or r.name, kind, *fields) for c in r.C]

    def pool(r, name=None, **k):
        b = r.fixed(name=name, **k)
        r.last = r.add(r.verdicts(b, [m for m in k.get("to", r.good) if not m.corrupt], name)["commit"], **(k | dict(parent=r.last) if k else {}))
        return b

    def quarter(r, lane, who=None, name=None, quarter=None):
        name, who = name or r.name, who or r.C + r.X
        given = r.ms[1].state(r.ms[1].heads().get(name) or r.ms[1].mark_())["lanes"].get(lane)
        return dict(kind="quarter", epoch=name, lane=lane, last=given[-1][0] if given else None, sigs=[x for m in who if (x := m.want_quarter(name=name, lane=lane))], quarter=quarter)

    def ready(r):
        """A mask, one pool and the key step."""
        r.M = r.masks()[0]
        r.b = r.pool()
        r.spin()
        return r

    def twins(r):
        """The cheaters play a second time, with the same keys and state."""
        out = []
        for c in r.C:
            t = copy.copy(c)
            t.store, t.mem, t.blocks, t.final, t.echoes, t.states, t.hdr, t.below = copy.deepcopy((c.store, c.mem, c.blocks, c.final, c.echoes, c.states, c.hdr, c.below))
            t.memo, t.mem["out"], t.mem["got"] = {}, {}, {k: v for k, v in t.mem["got"].items() if k[1][0] not in "wvbz"}
            t.mem["inbox"], t.mem["sigs"] = {k: v for k, v in t.mem["inbox"].items() if k[1][0] in ("mask", "link")}, {}
            out.append(t)
        r.nodes += out
        return out

    def falls(r):
        [c.expose() for c in r.C]
        return r.net.falls()

    def st(r, m=None, name=None): return (m := m or r.X[0]).state(m.head(name or r.name))
    def ended(r, b): return r.st()["batches"][b]["end"]

    def hush(r):
        """From now on the cheaters send nothing at all: no echo, dealing, signature or point."""
        r.__class__, r.ms, r.nodes = Quiet, r.good, r.good
        return r


class Quiet(Run):
    def false(r, *a, **k): return []
    def item(r, d, who=None, name=None, **lie): return super().item(d, who or r.good[-r.f - 1:], name, **lie)
    def deals(r, kind, who=None, name=None): return super().deals(kind, who or r.good, name)
    def quarter(r, lane, who=None, name=None, quarter=None): return super().quarter(lane, r.good, name, quarter)
    def rejoin(r, m, name=None, **k): return super().rejoin(m, name, quiet=True, **k)

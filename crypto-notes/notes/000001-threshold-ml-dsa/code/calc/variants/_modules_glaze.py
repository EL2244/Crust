"""Hosts that start the engine over modules: Glaze's dealer, key generation, load, start and first step of a pool (proofs/glaze-modules.md), and C1 of unaided Moulin on the form.

Keys, signatures and tags are ideal. A key holds no share of a signing key, since no step here reads one. Scaled: at most 8 parties (2 signers at the low digit 5), block numbers under 64, batches of 128 or 256 attempts and blocks of 512.
"""
from _inputs_kit import H
from _modules_engine import *

BOTH = ("short", "long")


def pair_keys(net, S): return {(a, b): net.rng.bytes(32) for a in S for b in S if a < b}
def name(gid): return H("g", gid)
def own_keys(keys, i, S): return {j: keys[min(i, j), max(i, j)] for j in S if j != i}


class Dealer(Party):
    """It is trusted. Each entry travels under a tag, on a key that it shares with the host."""

    def deal(s, row, form, hosts, seed=None, g=None):
        """form is one word, or a word for each entry. A listed dealer that is not the key's may copy a name g."""
        form = form if isinstance(form, dict) else dict.fromkeys(hosts, form)
        s.need(N_bound=row["N"] <= 8, one_form_in_all_entries=len(set(form.values())) == 1)
        seed, S, out = H("deal", seed or s.fresh(), row, min(form.values()) if s.keeps("form in deal stream") else ""), range(1, row["N"] + 1), {}
        for i, host in hosts.items():
            e = dict(g=g or H(seed, "g"), row=row, form=form[i], i=i, keys={j: H(seed, min(i, j), max(i, j)) for j in S if j != i}, own=H(seed, "own", i), share=H(seed, "share", i))
            e["digest"] = host.digest(e) if row.get("centred") else b""
            out[i] = dict(entry=e, tag=host.tag(e))
        return out


class Host(Party):
    def __init__(s, net, i, corrupt=False, default="ring"):
        super().__init__(net, i, corrupt)
        s.i, s.tk, s.held, s.ran, s.default, s.on = i, s.fresh(), {}, [], default, net.rule_on
        s.sk, s.vk = net.pair("sig")
        s.count, s.source, s.trusted, s.given, s.spent, s.live = 0, lambda: s.fresh(56), None, None, set(), set()

    def restart(s):
        s.run = s.asked = s.given = None
        s.count = s.count if s.keeps("count kept") else 0

    def tag(s, e): return H(s.tk, {k: v for k, v in e.items() if k != "form" or s.on("form in tag")})
    def digest(s, e): return H(e["g"], e["row"], e["share"], e["form"] if s.on("form in digest of entry") else "")
    def did(s, d): return H("description", {k: v for k, v in d.items() if k != "form" or s.on("form in description")})

    @step("entry", "tag")
    def load(s, entry, tag):
        if entry.keys() != {"g", "row", "form", "i", "keys", "own", "share", "digest"}:
            raise Refused("fields")
        if tag != s.tag(entry) or entry["form"] not in BOTH or entry["i"] != s.i:
            raise Refused("tag")
        if entry["row"].get("centred") and entry["digest"] != s.digest(entry):
            raise Refused("digest")
        s.need(N_bound=entry["row"]["N"] <= 8, one_record=entry["g"] not in s.held)
        s.write(entry)
        return True

    def write(s, e):
        """A record that takes the place of another under g ends the approval, session and coins which that one has left (specs/glaze.md, section 11)."""
        if s.keeps("taking ends coins") and s.held.get(e["g"], e) != e:
            s.live, s.run, s.asked, s.given = {x for x in s.live if x[0] != e["g"]}, None, None, None
        s.held[e["g"]] = e

    @step("g", "form")
    def change(s, g, form):
        s.need(form_stays=False)
        s.held[g]["form"] = form
        return True

    def first(s, d):
        s.need(description_has_a_form=d.get("form") in BOTH, N_bound=d["row"]["N"] <= 8, list_of_rows="list" not in d or d["row"]["N"] == d["row"]["T"])
        if d["vks"][s.i - 1] != s.vk:
            raise Refused("own key")

    @step("description")
    def generate(s, description):
        """The first step of key generation. The view starts from the description."""
        s.first(description)
        s.d, s.coin = description, s.fresh()
        return dict(coin=s.coin)

    @step("coins")
    def certify(s, coins):
        s.gid = H("key", s.did(s.d), coins)
        return dict(sig=s.net.sign(s.sk, s.gid))

    def keep(s, d, gid, sigs):
        if not all(s.net.valid(vk, x, gid) for vk, x in zip(d["vks"], sigs, strict=True)):
            raise Refused("signatures")
        g, keys = name(gid), {j: H(s.net.hidden, gid, min(s.i, j), max(s.i, j)) for j in range(1, d["row"]["N"] + 1) if j != s.i}
        s.need(one_record=s.held.get(g, dict(id=gid)).get("id") == gid)
        s.write(dict(g=g, id=gid, row=d["row"], form=d.get("form", s.default), i=s.i, keys=keys, own=H("own", gid, s.i, keys) if d["row"]["N"] > d["row"]["T"] else None))
        return True

    @step("sigs")
    def finish(s, sigs): return s.keep(s.d, s.gid, sigs)

    @step("description", "coins", "sigs")
    def recover(s, description, coins, sigs):
        """For N = T: anyone may supply these data."""
        s.first(description)
        gid = H("key", s.did(description), coins)
        s.need(pid_and_gid=gid == s.trusted)
        return s.keep(description, gid, sigs)

    def task(s, e, S, count, form): return H("glaze/pl", e["g"], S, count, e["row"]["n"], form if s.on("form in task") else "")

    def approve(s, g, S, B): s.asked = g, list(S), B

    @step("task", "count", "form")
    def start(s, task, count, form):
        """The caller has approved key, set and count of blocks. count and form are copies from the coordinator."""
        g, S, B = s.asked
        e = s.held[g]
        if S != sorted(set(S)) or s.i not in S or len(S) != e["row"]["T"] or S[-1] > e["row"]["N"] or B < 1:
            raise Refused("set")
        count, form = B * e["row"]["K"] if s.on("count formed") else count, e["form"] if s.on("form from the key") else form
        if task != s.task(e, S, count, form) or form not in BOTH:
            raise Refused("task")
        lay = Layout(count, e["row"]["n"])
        s.need(caps=lay.cts <= FORMS[form]["caps"][0] and len(lay.pairs) <= FORMS[form]["caps"][1], blocks_under_the_width=B < 64)
        s.count += 1
        s.run = Member(s.net, s.i, dict(st=Hs("hedge", e["own"], g, s.i, task, s.source(), s.count) if e["own"] else Hs("coins", s.fresh(64), task, s.i), task=task, S=S, count=count, n=e["row"]["n"], constants=form if s.on("constants by form") else "short", seed=H("engine-crs", g), keys=e["keys"]), s.corrupt)
        s.ran.append((g, form))
        return True

    def coins(s): s.live.add((s.asked[0], s.run.dg[:32])); return dict(pool=s.run.dg[:32], S=s.run.S, i=s.i, g=s.asked[0], n=s.run.lay.n, count=s.run.lay.count, E=s.run.out["E"])

    @step("pool", "S", "B", "coins?")
    def pool1(s, pool, S, B, coins=None):
        """The caller passes a key and the coins of a session in s.given. The message holds the count of blocks at its width."""
        if s.given is None or (s.given[1]["g"], s.given[1]["pool"]) not in s.live:
            raise Refused("no coins")
        g, c = s.given
        e, c = s.held[g], c if s.on("coins formed") or coins is None else coins
        if not 0 < B < 64:
            raise Refused("fields")
        s.need(coins_name=(c["pool"], c["S"], c["i"], c["g"], c["n"], c["count"]) == (pool, S, s.i, g, e["row"]["n"], B * e["row"]["K"]))
        s.need(coins_used_up=pool not in s.spent)
        s.spent.add(pool)
        s.names, s.E = [(pool, s.i, b % 64) for b in range(B)], c["E"]
        return True


class Place(Party):
    """One party of a committee of unaided Moulin, with a stored share."""

    def __init__(s, net, i, committee, keys, seed, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.share, s.ran, s.on, s.told = i, dict(committee=committee, keys=keys, seed=seed), [], net.rule_on, None

    def hash(s, c): return H("committee", {k: v for k, v in c.items() if k != "high" or s.on("form in committee")})

    @step("task")
    def start(s, task):
        """The byte of the key set is read as a high and a low digit."""
        c, S, kind = s.share["committee"], task["S"], task["kind"]
        if task["committee"] != s.hash(c) or S != sorted(set(S)) or s.i not in S or len(S) < c["T"] or S[-1] > c["N"]:
            raise Refused("C1")
        if not task.keys() <= {"kind", "count", "committee", "S", "new", "high"}:
            raise Refused("fields")
        s.need(form_in_committee="high" not in task)
        high = c["high"] if s.on("form in committee") else task.get("high", c["high"])
        s.need(byte_listed=c["low"] in {5: (0, 1, 2, 3), 3: (0, 4, 5, 6)}.get(high, ()),
               kind=kind in (3, 2 if c["low"] < 4 else 5), size_of_the_set=len(S) <= {5: 2}.get(c["low"], 8), count_of_attempts=task["count"] in {3: (0,), 5: (512,)}.get(kind, (128, 256)))
        if kind == 3:
            if s.told is None or task["new"] != s.hash(s.told):
                raise Refused("C1")
            s.need(form_at_resharing=(s.told["high"], s.told["low"]) == (high, c["low"]))
        s.ran.append((kind, high))
        if kind in (2, 5):
            s.run = Member(s.net, s.i, dict(task=H(task), S=S, count=task["count"], n=3, constants="short" if high == 5 else "long", seed=s.share["seed"], keys=s.share["keys"]), s.corrupt)
        return True

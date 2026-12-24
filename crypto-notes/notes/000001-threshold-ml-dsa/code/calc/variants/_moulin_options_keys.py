"""Parties for moulin_options_keys_inputs.py.

A short batch on linear forms: a deal from run keys, one padded sum with a test of fit in place of the check, the commit point, the key's entry by OpenLong, and phases of four messages.
Outputs are numbered as in Algorithm 1 of specs/moulin-majority.md, so the f + 1 masks of the key are the outputs of one dealing. Comb, its coin and its blind are single values of the field.
The other values of its echo, and the openings of v and b, are left out. A message that begins with "miss" ends its phase on the third reply. Options: keys (option 2), tagkeys (its tag keys), sign (option 3), layer (the sealed layer).
"""
import copy
import functools

from _inputs_kit import H, PRIME, Net, Party, Refused, flow, plain, rising, step, xor
from _moulin_fresh_keys import read

ZERO, BATCH, PHASE = bytes(32), (0, 0, "deal", "dealt", "check", "commit", "long", "entry", None), (0, "start", "w", "pick", "z", None)
num = lambda *a: int.from_bytes(flow(8, "num", a), "little") % (PRIME - 1) + 1
same = lambda a, b: repr(plain(a)) == repr(plain(b))
weight = lambda j, S: read({l: int(l == j) for l in S}) % PRIME
fits = lambda pts, f: all(read(dict(list(pts.items())[:f + 1]), j) == v for j, v in pts.items())
value = lambda L, k, f: read({j: v[k] for j, v in list(L.items())[:f + 1]})
Q = lambda vec, j: sum(v * pow(j, k, PRIME) for k, v in enumerate(vec))
peers = lambda j, S, D: [l for l in S if l != j and (j in D or l in D)]


def coefficients(pts):
    """The coefficients of the polynomial through these points."""
    out = [0] * len(pts)
    for j, v in pts.items():
        poly, den = [1], 1
        for l in pts:
            if l != j:
                poly, den = [((poly[k - 1] if k else 0) - l * (poly[k] if k < len(poly) else 0)) % PRIME for k in range(len(poly) + 1)], den * (j - l) % PRIME
        out = [o + v * (c * pow(den, -1, PRIME) % PRIME) for o, c in zip(out, poly)]
    return out


def tagged(due, j, G, D, opts):
    """The receivers of tags from j in a round."""
    return peers(j, G, D) * ("keys" in opts) if due == "deal" else [] if due in ("z", None) else [l for l in G if l != j]


def entry(due, i, j, common, private):
    """The entry under the tag from i to j, as a reply gives it."""
    return private["hashes"][i] if due == "deal" else private["shares"][i] if due == "long" else common["list"][i] if due in ("check", "entry", "w") else None


class World(Net):
    def builds(W, rule):
        W.met.add(rule)
        return rule not in W.drop

    def committee(W, N, T, bad, opts, hosts=(), false=None, weak=None):
        """A committee with a stored sharing. hosts gives machines that also serve another committee. false lists a key of the adversary at this index, and weak a key from a seed of zeros."""
        f, hosts = (T - 1) // 2, dict(hosts)
        W.boxes = getattr(W, "boxes", {})
        ids = {j: W.pair("sig") for j in range(1, N + 1)}
        if weak:
            ids[weak] = ZERO, flow(32, "sig", ZERO)
            W.sks[ids[weak][1]] = ZERO
        listed = {j: ids[j][1] for j in ids}
        W.evil = W.pair("sig")
        W.tell(W.evil[0], ZERO)
        if false:
            listed[false] = W.evil[1]
        C = dict(dsc=dict(N=N, T=T, f=f, vks=listed), name=W.rng.bytes(8), kh=W.rng.bytes(8), key=W.secret(f + 1), bad=sorted(bad), good=[j for j in ids if j not in bad], all=list(ids), opts=set(opts), p={})
        co, pair = W.stream(W.rng.bytes(32), f * (f + 1), "sharing").reshape(f + 1, f), {(i, j): W.rng.bytes(32) for i in ids for j in ids if i < j}
        C["p"] = {j: hosts.get(j) or Signer(W, j, j in bad) for j in ids}
        made = all([p.made(dsc=C["dsc"], j=j, sk=ids[j][0]) for j, p in C["p"].items()])
        for j, p in C["p"].items() if made else ():
            rec = dict(dsc=C["dsc"], j=j, kh=C["kh"], s=[k + Q([0, *c], j) for k, c in zip(C["key"], co)], pair={l: pair[min(j, l), max(j, l)] for l in ids if l != j}, sk=ids[j][0])
            p.store[C["name"]] = rec
            p.set(dsc=H(C["dsc"]), opts=set(opts))
            if j in bad:
                W.show([rec["s"], rec["pair"], rec["sk"]])
        return C

    def seal(W, content, keys, th=None):
        """th is the further input of the stream of an answer. It is public, so it stops only a reader that forms another one."""
        handle = W.rng.bytes(16)
        W.boxes[handle] = keys, content, th
        return handle

    def unseal(W, handle):
        keys, content, _ = W.boxes[handle]
        return W.show(copy.deepcopy(content)) if set(keys) <= W.close() else None

    def sums(W, C=None):
        """The independent sums on all keys, or on the key of C alone, that the view fixes once the adversary has opened each box that it can. A sum is its list of weights."""
        shut = set(W.boxes)
        while new := {h for h in shut if W.unseal(h) is not None}:
            shut -= new
        known, own, pivots = W.close(), [k for x in C["key"] for k in x.c] if C else W.keyvars, {}
        hidden = {v for (k, _, _), v in W.var.items() if k not in known} | set(W.keyvars) - set(own)
        for form in W.forms:
            r = {k: v for k, v in form.c.items() if k in hidden or k in own}
            while r:
                lead = max(r, key=lambda k: (k in hidden, k))
                if lead not in pivots:
                    pivots[lead] = {k: v * pow(r[lead], -1, PRIME) % PRIME for k, v in r.items()}
                    break
                t, p = r[lead], pivots[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
        return [[p.get(k, 0) for k in own] for lead, p in pivots.items() if lead not in hidden]

    def tag(W, key, label, i, j, th, x): return W.F(key, "echo", label, i, j, th if label != "deal" or W.builds("th in the tag on a run key") else 0, x)
    def tuple(W, label, i, j, th, x): return H(label, i, j if W.builds("receiver in the tuple") else 0, th, x)
    def rid(W, task, inv, lst): return H("rid", task, inv, lst if inv is None or W.builds("list in rid") else 0)
    def run_key(W, root, rid): return W.F(root, "run", rid) if W.builds("run keys from rid") else root
    def weak(W, vk): return vk == flow(32, "sig", ZERO)


def ending(f):
    """A refused list, task or reply ends the run."""
    @functools.wraps(f)
    def run(s, chan, **m):
        try:
            return f(s, chan, **m)
        except Refused:
            s.runs.pop(chan, None)
            raise
    return run


class Signer(Party):
    def __init__(s, W, name, corrupt=False):
        super().__init__(W, name, corrupt)
        s.store, s.setting, s.runs, s.approved, s.lie, s.fake, s.build = {}, {}, {}, set(), {}, set(), 0

    def held(s, ok):
        if not ok:
            raise Refused("held")

    @step("dsc", "opts")
    def set(s, dsc, opts):
        s.need(no_tag_keys_under_the_layer=not {"tagkeys", "layer"} <= opts)
        s.held(not {"tagkeys", "sign"} <= opts)
        s.setting[dsc] = opts

    @step("dsc", "j", "sk")
    def made(s, dsc, j, sk):
        """The test of Admit in the key run, which needs all parties. The run itself is ideal."""
        s.need(own_key_in_the_key_run=dsc["vks"][j] == flow(32, "sig", sk))
        return True

    def admit(s, m):
        s.held(m["name"] in s.store)
        rec = s.store[m["name"]]
        s.held(m["dsc"] == H(rec["dsc"]) and m["kh"] == rec["kh"] and m["dsc"] in s.setting)
        s.need(options_equal_the_setting=m["opts"] == s.setting[m["dsc"]], own_key_in_a_batch="sign" not in m["opts"] or rec["dsc"]["vks"][rec["j"]] == flow(32, "sig", rec["sk"]))
        return rec

    def copy(s, chan, new): s.runs[new] = copy.deepcopy(s.runs[chan])
    def pair(s, B, l): return ZERO if l in s.fake else B["keys"][l]

    def tkey(s, B, i, j):
        """The key of tags from i to j."""
        W, l = s.net, i + j - B["j"]
        if "tagkeys" not in B["opts"]:
            return B["rec"]["pair"][l]
        if l in s.fake or l not in B["list"]:
            return ZERO
        return s.lie.get("tkey", {}).get((i, j)) or W.F(B["keys"][l] if W.builds("tag keys from the pairwise key") else B["first"].get(l, B["keys"][l]), "tagkey", B["h"] if W.builds("h in tag keys") else 0, *((i, j) if W.builds("one direction") else sorted((i, j))))

    def under(s, B, i, j, label): return B["rec"]["pair"][i + j - B["j"]] if label in ("deal", "long") and not s.net.builds("each tag under the tag key") else s.tkey(B, i, j)

    @step("chan", "inv")
    def invite(s, chan, inv):
        rec = s.admit(inv)
        s.held("keys" in inv["opts"] and rising(inv["to"]) and rec["j"] in inv["to"] and chan not in s.runs)
        s.runs[chan] = dict(rec=rec, keys=rec["pair"], j=rec["j"], opts=inv["opts"], inv=inv, nonce=s.fresh(), rnd=0, first={})
        return dict(nonce=s.runs[chan]["nonce"])

    @step("chan", "lst")
    @ending
    def listed(s, chan, lst):
        B, W = s.runs.get(chan), s.net
        s.held(B and B["rnd"] == 0 and "list" not in B and set(lst) <= set(B["inv"]["to"]))
        s.need(own_nonce=lst.get(B["j"]) == B["nonce"])
        j, h = B["j"], H(B["inv"], lst)
        B.update(list=lst, h=h, roots={l: s.lie.get("root", {}).get(l) or W.F(s.pair(B, l), "root", h, min(j, l), max(j, l)) for l in lst if l != j})
        return {l: [H("root", h, r)] + [H("tagkey", h, a, b, s.tkey(B, a, b)) for a, b in (sorted((j, l)), sorted((j, l))[::-1]) if "tagkeys" in B["opts"]] for l, r in B["roots"].items()}

    @step("chan", "task", "second?")
    @ending
    def task(s, chan, task, second=None):
        B, S = s.runs.get(chan), task["S"]
        if B is None:
            rec = s.admit(task)
            s.held("keys" not in task["opts"])
            B = dict(rec=rec, keys=rec["pair"], j=rec["j"], nonce=s.fresh(), rnd=1, inv=None)
        else:
            s.held("list" in B)
            s.need(one_task=B["rnd"] == 0)
            if B["rnd"]:
                B, chan = copy.deepcopy(B["before"]), second
            s.need(task_repeats_the_invitation=all(task[k] == B["inv"][k] for k in ("dsc", "name", "kh", "opts")), sets_in_the_list=set(S) <= set(B["list"]))
            B["before"] = copy.deepcopy(B) if not s.keeps("one task") else None
            if not s.keeps("share loaded at the invitation"):          # without the rule the share is read again, while roots and tag keys stay
                B["rec"] = s.admit(task)
            s.need(options_equal_the_setting=task["opts"] == s.setting[H(B["rec"]["dsc"])])
        d = B["rec"]["dsc"]
        s.held(rising(S) and B["j"] in S and 0 <= task["K"] and d["T"] <= task["W"] <= len(S) and S[-1] <= d["N"] and all(set(p) <= set(S) for p in task["pairs"]))
        B.update(task=task, opts=task["opts"], f=d["f"], S=S, D=S[:2 * d["f"] + 1], W=S[:task["W"]], log=[], ph={}, left=set(range(task["K"])), partners={sum(p) - B["j"] for p in task["pairs"] if B["j"] in p})
        s.runs[chan] = B
        return s.begin(B, B["list"]) if B["inv"] else dict(nonce=B["nonce"])

    def begin(s, B, lst):
        W, j = s.net, B["j"]
        rid = W.rid(B["task"], B["inv"], lst)
        rk = {l: W.run_key(ZERO if l in s.fake else B["roots"].get(l, ZERO), rid) if B["inv"] else W.F(B["keys"][l], "run", rid, min(j, l), max(j, l)) for l in peers(j, B["S"], B["D"])}
        rk |= s.lie.get("rk", {})
        B.update(rid=rid, th=rid, rk=rk, first=dict(rk), rnd=2, roots={l: r for l, r in B.get("roots", {}).items() if l in rk})
        return s.send(B, 0, body(W, B, None))

    def send(s, B, phase, m):
        """Adds tags, logs their tuples, signs for partners, and seals the message where the layer asks for it."""
        W, j, R = s.net, B["j"], B["ph"][phase] if phase else B
        due = (PHASE if phase else BATCH)[R["rnd"]]
        m = s.lie.get(due, lambda m: m)(m)
        G, label = B["S"] if R["rnd"] <= 5 and not phase else B["W"], R.get("label", due) if due == "pick" else due
        x = lambda l: m["hashes"][l] if due == "deal" else Q(m["body"], l) if due == "long" else m["body"] if due in ("check", "entry", "w") else None
        to, sealed = [l for l in tagged(due, j, G, B["D"], B["opts"]) if due == "deal" or l in B["W"]], "layer" in B["opts"] and not phase and R["rnd"] >= 3
        views = [W.F(B["rec"]["pair"][l], "view", l, j, R["th"]) for l in G if l != j] if sealed else None
        m["tags"] = {l: W.tag(s.under(B, j, l, label), label, j, l, R["th"], x(l)) for l in to} | {l: ZERO for l in s.lie.get("tags", {}).get(due, ())}
        if "sign" in B["opts"]:
            B["log"] = B["log"] * bool(s.corrupt or s.keeps("whole log")) + [(phase, R["rnd"], l, W.tuple(label, j, l, R["th"], x(l)), R["th"], views) for l in to]
            lst = [(l, W.tuple(label, j, l, R["th"], x(l))) for l in to if l in B["partners"]]
            if lst and "bare" not in s.lie:
                m["sig"] = lst, W.sign(B["rec"]["sk"], "tuples", lst)
        R.update(sent=copy.deepcopy(m), due=due, label=label, G=G, views=views)
        if due == "commit":
            B.pop("rk"), B.pop("roots")
        if due == "commit" and j not in B["W"] or due == "z" and not B["left"]:
            s.last(B)
        return dict(view={l: W.F(B["rec"]["pair"][l], "view", j, l, R["th"]) for l in G if l != j}, box=W.seal(m, views)) if sealed else m

    def last(s, B):
        """After its last message a party keeps the log, with all that a stream reads."""
        B["log"] = B["log"] * bool(s.corrupt or s.keeps("log outlasts the last message"))
        B["log"] = [e if s.corrupt or s.keeps("th in the log") else (*e[:4], ZERO, *e[5:]) for e in B["log"]]

    def passes(s, B, R, i, lst, sig, x, more={}):
        """A signature of i on a list that holds the tuple which this party forms."""
        W, j = s.net, B["j"]
        pick = lambda k, own, rule: more[k] if k in more and not s.keeps(rule) else own
        vk = pick("vk", B["rec"]["dsc"]["vks"][pick("signer", i, "key of the named sender")], "keys from the description")
        h = W.tuple(pick("label", R["label"], "own label"), i, j, pick("th", R["th"], "own th"), pick("entry", x, "entry of the kept reply"))
        place = [g for l, g in lst if l == j] == [h] if s.keeps("own place in the list") else h in [g for _, g in lst]
        return "sign" in B["opts"] and not (W.weak(vk) and s.keeps("no weak key")) and place and W.valid(vk, sig, "tuples", lst)

    @step("chan", "phase", "common", "private")
    @ending
    def reply(s, chan, phase, common, private):
        B, W = s.runs.get(chan), s.net
        s.held(B and (phase in B["ph"] if phase else 1 <= B["rnd"] <= 7 and (B["rnd"] != 5 or B["j"] in B["W"])))
        R, j = B["ph"][phase] if phase else B, B["j"]
        if R is B and B["rnd"] == 1:
            s.held(common["nonces"].get(j) == B["nonce"] and set(common["nonces"]) == set(B["S"]))
            return s.begin(B, common["nonces"])
        s.need(no_reply_in_a_wait="wait" not in R)
        due, G = R["due"], R["G"]
        if "layer" in B["opts"] and not phase and not s.corrupt:
            s.held(common["priv"][j] == H(private) and (not R["views"] or private["view"] == functools.reduce(xor, R["views"])))
        s.held(due != "deal" or set(private["hashes"]) == set(B["rk"]) and set(private["points"]) == {i for i in B["D"] if i != j and j not in following(B, i)})
        s.held(due != "long" or set(private["shares"]) == set(G) - {j})
        s.held(due not in ("check", "entry", "w") or set(common["list"]) == set(G) and (s.corrupt or same(common["list"][j], R["sent"]["body"])))
        if due == "deal" and B["inv"] and not s.keeps("tags before hashes") and not s.corrupt and s.opens(B, chan, private):
            return s.opens(B, chan, private, True)
        senders = [i for i in G if j in tagged(due, i, G, B["D"], B["opts"]) and (due == "deal" or j in B["W"])]
        good = lambda i, x: private["tags"].get(i) == W.tag(s.under(B, i, j, R["label"]), R["label"], i, j, R["th"], x) or i in private.get("sigs", ()) and s.passes(B, R, i, *private["sigs"][i], x)
        false = [i for i in s.lie.get("complain", {}).pop(due, ()) if i in B["S"]] if s.corrupt else [i for i in senders if not good(i, entry(due, i, j, common, private))]
        if not false:
            return s.proceed(B, chan, phase, common, private)
        out = dict(complaint=false if "sign" in B["opts"] and (s.corrupt or s.keeps("each failed tag")) else false[:1], phase=phase, rnd=R["rnd"]) | s.lie.get("stale", {}).get(due, {})
        if "sign" in B["opts"]:
            B["partners"] |= set(out["complaint"])
            if not s.corrupt and not s.keeps("waits"):
                return s.proceed(B, chan, phase, common, private)
            R["wait"] = set(out["complaint"]), common, private
            return out
        if "tagkeys" in B["opts"]:
            out["key"] = s.lie.get("shown") or s.tkey(B, false[0], j)
        if "tagkeys" not in B["opts"] or s.corrupt or s.keeps("a complaint drops the batch"):
            del s.runs[chan]
        return out

    def opens(s, B, chan, private, act=False):
        off = [l for l in s.lie.get("open", ()) if l in B["rk"]] if s.corrupt else [l for l in B["rk"] if private["hashes"][l] != H("rk", B["rk"][l])]
        if off and act and (s.corrupt or s.keeps("an opening drops the batch")):
            del s.runs[chan]
        return off and dict(opening=off[0], root=s.lie.get("shown") or B["roots"][off[0]])

    def proceed(s, B, chan, phase, common, private, tests=True):
        """The tests after Auth, and the next message."""
        W, R = s.net, B["ph"][phase] if phase else B
        if R["due"] == "deal" and B["inv"]:
            out = s.opens(B, chan, private, True)
            if out and not B.get("opened"):
                B["opened"] = True
                return out
            B["roots"] = {}
        if tests and not s.corrupt:
            s.held(tested(B, R, common, private))
        R["th"], R["rnd"] = H(R["th"], common), R["rnd"] + 1
        if R is B and B["rnd"] == 8:
            B["opened key"] = coefficients(dict(list(common["list"].items())[:B["f"] + 1]))
            return None
        if R["due"] == "pick" and R["m"].startswith(b"miss"):
            del B["ph"][phase]
            return None if B["left"] else s.last(B)
        if R["due"] == "w":
            R["w"] = value(common["list"], 0, B["f"])
            R["c"] = num("c", R["m"], R["w"], s.build)
            R["label"] = "pick", R["c"]
        return s.send(B, phase, body(W, B, dict(common=common, private=private), R))

    @step("chan", "phase", "sender", "lst", "sig", "vk?", "signer?", "label?", "th?", "entry?")
    def forward(s, chan, phase, sender, lst, sig, **more):
        B = s.runs.get(chan)
        R = B and (B["ph"].get(phase) if phase else B)
        s.held(R and "wait" in R and sender in R["wait"][0])
        left, common, private = R["wait"]
        s.held(s.corrupt or s.passes(B, R, sender, lst, sig, entry(R["due"], sender, B["j"], common, private), more))
        left.discard(sender)
        if left and (s.corrupt or s.keeps("each named sender")):
            return None
        del R["wait"]
        try:
            return s.proceed(B, chan, phase, common, private, s.keeps("tests after the wait"))
        except Refused:
            del s.runs[chan]
            raise

    @step("chan", "phase", "rnd", "to", "tuple?")
    def ask(s, chan, phase, rnd, to, tuple=None):
        B, W = s.runs.get(chan), s.net
        s.held(B and "sign" in B["opts"] and "mute" not in s.lie and (s.corrupt or s.keeps("answers in a wait") or "wait" not in B))
        mine = [e for e in B["log"] if e[2] == to]
        at = [k for k, e in enumerate(mine) if e[:2] == (phase, rnd)]
        if tuple and not s.keeps("signs its log only"):
            mine, at = [(phase, rnd, to, W.tuple(*tuple), None, None)], [0]
        s.held(at)
        B["partners"].add(to)
        out = []
        for p, r, l, h, th, views in mine[at[0]:None if s.corrupt or s.keeps("later tuples") else at[0] + 1]:
            lst = [(l, h)]
            g = dict(lst=lst, sig=s.lie.get("sig") or r > rnd and s.lie.get("later") or W.sign(B["rec"]["sk"], "tuples", lst))
            if views:
                g = dict(box=W.seal(g, views, th))
            out.append((p, r, g))
        return out

    @step("chan")
    def end(s, chan):
        B, W = s.runs.get(chan), s.net
        s.held(B)
        if s.corrupt or "wait" not in B or s.keeps("End ends the wait"):
            del s.runs[chan]
        if "rk" not in B:
            return None
        j, out = B["j"], dict(keys=B["rk"])
        if not W.builds("no root on End"):
            out["roots"] = B["roots"]
        if not W.builds("no tag key on End") and "tagkeys" in B["opts"]:
            out["tagkeys"] = [s.tkey(B, j, l) for l in B["S"] if l != j]
        k, others = B["rec"]["pair"], [l for l in B["S"] if l != j]
        return dict(failed={l: W.F(k[l], "failed", j, l, B["rid"]) for l in others}, box=W.seal(out, [W.F(k[l], "failed", l, j, B["rid"]) for l in others])) if "layer" in B["opts"] else out

    @step("chan")
    def timeout(s, chan): s.runs.pop(chan, None)

    @step("chan", "a", "m")
    def request(s, chan, a, m):
        B = s.runs.get(chan)
        s.held(B and "opened key" in B and a in B["left"] and m in s.approved)
        s.need(no_phase_in_a_wait=not any("wait" in R for R in B["ph"].values()))
        B["left"].discard(a)
        th = H(B["th"], a, m)
        B["ph"][th] = dict(th=th, rnd=1, a=a, m=m)
        return s.send(B, th, dict(body=None))


def following(B, i): return [B["D"][(B["D"].index(i) + k) % len(B["D"])] for k in range(1, B["f"] + 2)]


def body(W, B, x, R=None):
    """The message that follows a reply, without tags. A replay runs it on disclosed run keys."""
    j, S, D, f, K = B["j"], B["S"], B["D"], B["f"], B["task"]["K"]
    count, R = f + 2 * K + 3, R or B          # masks of the key, nonces, values of w, the value of the padded sum and the blind of Comb
    n = -(-count // (f + 1))
    if R is not B:
        return dict(body=[B["out"][f + 1 + K + R["a"]]] if R["rnd"] == 2 else [B["out"][f + 1 + R["a"]] + R["c"] * B["rec"]["s"][0]] if R["rnd"] == 4 else None)
    rk, nxt = B.get("rk"), lambda i: following(B, i)
    if B["rnd"] == 2:
        pts = {l: W.stream(rk[l], n, "point", j, l) for l in nxt(j)} if j in D else {}
        B["own"] = read(pts, j) if pts else None
        return dict(body={l: read(pts, l) + W.stream(rk[l], n, "deal", j, l) for l in S if pts and l != j and l not in pts}, hashes={l: H("rk", k) for l, k in rk.items()})
    if B["rnd"] == 3:
        pts = {i: B["own"] if i == j else W.stream(rk[i], n, "point", i, j) if j in nxt(i) else x["private"]["points"][i] - W.stream(rk[i], n, "deal", i, j) for i in D}
        B["out"] = [sum(p[k // (f + 1)] * pow(i, k % (f + 1), PRIME) for i, p in pts.items()) for k in range(count)]
        pad = sum((1 if l > j else -1) * W.stream(rk[l], 1, "pad")[0] for l in D if l != j) if j in D else 0
        return dict(body=None, term=weight(j, D) * B["out"][-2] + pad if j in D else 0)
    if B["rnd"] == 4:
        B["sum"], g = x["common"]["sum"], num("coin", B["th"])
        return dict(body=[B["out"][-2], B["out"][-1] + sum(v * pow(g, k + 1, PRIME) for k, v in enumerate(B["out"][:-1]))])
    if B["rnd"] == 6:
        return dict(body=[a - b for a, b in zip(B["rec"]["s"], B["out"])])
    if B["rnd"] == 7:
        return dict(body=read(dict(list((x["private"]["shares"] | {j: Q(B["sent"]["body"], j)}).items())[:f + 1])))
    return dict(body=None)


def tested(B, R, common, private):
    """Fit, and the stand-in for the check."""
    f, L, due = B["f"], common.get("list"), R["due"]
    if due == "long":
        return fits(private["shares"] | {B["j"]: Q(R["sent"]["body"], B["j"])}, f)
    if due == "entry":
        return fits(L, f)
    return due not in ("check", "w") or all(fits({l: v[k] for l, v in L.items()}, f) for k in range(1 + (due == "check"))) and (due == "w" or value(L, 0, f) == B["sum"])

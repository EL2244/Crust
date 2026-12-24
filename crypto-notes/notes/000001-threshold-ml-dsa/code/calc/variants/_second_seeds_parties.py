"""Parties for second_seeds_inputs.py: hosts, dealers and takers of reports, with the tests of Tables 2a, 2b and 6a of proofs/second-committees-seeds.md.

The set-up is Algorithm 6 of the engine on an ideal KEM. The key and the tag keys are single values, held as linear forms. The check of the engine is ideal: a false public key passes only at a holder whose seeds are all known.
A test under base() raises Refused("base") and has no switch and no row. A rule with a name has a row, also where a crate makes the same test, as on N and f beside a record, the digest of the holders, the origin at a share, the profile of a deal and the form of a record. A batch sends the point of the key under a mask from seeds, and the point of each tag key under a pad toward its owner.
"""
from collections import Counter
from itertools import combinations

from _inputs_kit import *

CAP, RUN = 5, ("run",)
origin = lambda vk: ("dealer", H("origin", vk))
total = lambda xs: sum(xs, Lin(0))
handed = lambda name, x: H("handed", name, x["j"], *((x["pair"], x["seeds"]) if "seeds" in x else (x["s"], x["K"], x["own"])))      # the digest on what a number was dealt


def phi(U, j):
    out = 1
    for u in U:
        out = out * (u - j) * pow(u + 1, -1, PRIME) % PRIME
    return out


def base(ok):
    if not ok:
        raise Refused("base")


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.boxes, n.opened, n.joined, n.keys, n.toward, n.released = {}, set(), {}, {}, Counter(), set()

    def seal(n, key, load):
        box = H("box", key, load)
        n.boxes[box] = key, wire(load)
        return box

    def unseal(n, key, box):
        base(box in n.boxes and n.boxes[box][0] == key)
        return wire(n.boxes[box][1])

    def close(n):
        while True:
            known = super().close()
            new = [b for b, (k, _) in n.boxes.items() if b not in n.opened and b in known and k in known]
            if not new:
                return known
            n.opened.update(new)
            n.show([n.boxes[b][1] for b in new])

    def reads(n, target):
        """True if the view fixes this form."""
        known = n.close()
        hidden, pivots = {v for (k, _, _), v in n.var.items() if k not in known} | set(n.keyvars), {}

        def cut(form):
            r = {k: v for k, v in form.c.items() if k in hidden}
            while r and max(r) in pivots:
                t, p = r[max(r)], pivots[max(r)]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
            return r
        for form in n.forms:
            if r := cut(form):
                pivots[max(r)] = {k: v * pow(r[max(r)], -1, PRIME) % PRIME for k, v in r.items()}
        return not cut(target)

    def both(n, a, b, *label):
        out = flow(32, a, b, label)
        n.rule((a, b), out)
        return out

    def one(n, key, *label): return n.stream(key, 1, *label)[0]

    def true_key(n, rid, N, f):
        """The public key of a key generation that all have joined on equal seeds."""
        parts, seeds = n.joined.get(rid, {}), {}
        if len(parts) < N or any(seeds.setdefault(U, k) != k for p in parts.values() for U, k in p.items()):
            return None
        key = total(n.one(k, "key", rid) for k in seeds.values())
        n.keys[H("pk", key)] = key
        return H("pk", key)


class Host(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.lines, s.lists, s.forms, s.names, s.kids, s.recs, s.words, s.dead = {}, {}, {}, set(), {}, {}, {}, set()
        s.lasting, s.spare = s.pair("sig"), []      # a key for reports that a cheater, or a host without the rule, uses on all lines
        s.restart()

    def pair(s, kind):
        sk, pk = s.net.pair(kind)
        if s.corrupt:
            s.net.tell(sk)
        return sk, pk

    def restart(s):
        s.procs, s.gens, s.runs, s.hands, s.counts, s.by_pk = {}, {}, {}, {}, Counter(), {}
        s.words = {}
        [r["appr"].clear() for r in s.recs.values()]
        [r["marks"].clear() for r in s.recs.values() if not s.keeps("mark on disk")]

    def read(s):
        """A fall: the adversary reads disk and memory and holds the machine from now on."""
        s.net.show([s.lasting, s.lines, s.forms, s.recs, s.procs, s.gens, s.runs, s.hands, s.spare])
        s.corrupt = True

    def draw(s):
        (d, ek), (lsk, lvk), (ldk, lek) = s.pair("kem"), s.pair("sig"), s.pair("kem")
        rsk, rvk = s.pair("sig") if s.keeps("report key of line") else s.lasting
        if not (s.keeps("keys apart") or s.corrupt):      # the seed comes from the key for reports
            d = s.net.F(rsk, "kem", len(s.lines))
            s.net.sks[ek := flow(32, "kem", d)] = d
        s.lines[ek] = dict(d=d, count=0, links={lvk: lsk}, rsk=rsk, lasting=None if s.keeps("fresh link") else (ldk, lek))
        return ek, lvk, rvk

    def relink(s, ek):
        lsk, lvk = s.pair("sig")
        s.lines[ek]["links"] = (s.lines[ek]["links"] if s.keeps("old links stay") else None) or {}
        s.lines[ek]["links"][lvk] = lsk
        return lvk

    @step("N", "f", "keys", "digest?")
    def take_list(s, N, f, keys, digest=None):
        own = [j for j, k in enumerate(keys) if s.lines.get(k, {}).get("d")]
        base(len(keys) == N == len(set(keys)) and N > 2 * f > 0 and own)
        terms = N, f, H("holders", keys) if s.keeps("digest") or digest is None else digest
        s.need(digest_test=H("holders", keys) == terms[2])
        s.lists[terms] = dict(keys=keys, j=own[0], ek=keys[own[0]])
        return terms

    @step("terms", "word")
    def start(s, terms, word):
        base(terms in s.lists and s.lines.get(s.lists[terms]["ek"], {}).get("d"))
        L = s.lists[terms]
        s.need(digest_test=H("holders", L["keys"]) == terms[2], word=word, cap=s.count(L["ek"]) < CAP)
        if s.keeps("count first"):
            s.count(L["ek"], 1)
        x = s.fresh(64)
        s.procs[H("salt", x)] = dict(L, terms=terms, s=x, at=1)
        return H("salt", x)

    def count(s, ek, up=0):
        at, k = (s.lines[ek], "count") if s.keeps("count on disk") else (s.counts, ek)
        at[k] += up
        return at[k]

    def proc(s, salt, at):
        base(s.procs.get(salt, {}).get("at") == at)
        s.procs[salt]["at"] += 1
        return s.procs[salt]

    @step("salt", "salts")
    def two(s, salt, salts):
        p = s.proc(salt, 1)
        base(len(salts) == p["terms"][0] and salts[p["j"]] == salt)
        p["name"], d = H("run name", p["terms"], p["keys"], salts), s.lines[p["ek"]]["d"]
        out = {l: s.net.encaps(k, s.net.both(d, p["s"], p["name"], p["j"], l)) for l, k in enumerate(p["keys"]) if l != p["j"]}
        s.net.toward.update([] if s.corrupt else [(p["ek"], p["keys"][l]) for l in out])
        p["e"], x = {l: e for l, (_, e) in out.items()}, p.pop("s")
        s.spare += [] if s.keeps("erase coins") else [x]
        return {l: c for l, (c, _) in out.items()}

    @step("salt", "cts")
    def three(s, salt, cts):
        p = s.proc(salt, 2)
        (N, f, _), j, got = p["terms"], p["j"], {l: s.net.decaps(s.lines[p["ek"]]["d"], c) for l, c in cts.items()}
        base(got.keys() == p["e"].keys())
        p["pair"] = {l: s.net.both(*((e, got[l]) if j < l else (got[l], e)), p["name"], min(j, l), max(j, l)) for l, e in p.pop("e").items()}
        p["seeds"], parts = {}, {l: {} for l in got}
        for U in combinations(range(N), f):
            rest = [l for l in range(N) if l not in U]
            a, b = rest[sum(U) % len(rest)], rest[(sum(U) + 1) % len(rest)]
            if j in (a, b):
                p["seeds"][U] = s.net.F(p["pair"][a + b - j], "seed", U)
            if j == a:
                [parts[l].update({U: p["seeds"][U]}) for l in rest if l not in (a, b)]
        return {l: s.net.seal(s.net.F(p["pair"][l], "send", j, l), x) for l, x in parts.items()}

    def echo(s, p, a, b): return s.net.F(p["pair"][a + b - p["j"]], "echo", a, b, H({U: k for U, k in p["seeds"].items() if a not in U and b not in U}))

    @step("salt", "parts")
    def four(s, salt, parts):
        p = s.proc(salt, 3)
        base(parts.keys() == p["pair"].keys())
        [p["seeds"].update(s.net.unseal(s.net.F(p["pair"][l], "send", l, p["j"]), x)) for l, x in parts.items()]
        return {l: s.echo(p, p["j"], l) for l in parts}

    @step("salt", "macs")
    def five(s, salt, macs):
        p = s.proc(salt, 4)
        del s.procs[salt]
        base(all(macs.get(l) == s.echo(p, l, p["j"]) for l in p["pair"]) and p["name"] not in s.forms)
        if not s.keeps("count first"):
            s.count(p["ek"], 1)
        s.forms[p["name"]] = dict(origin=RUN, **{k: p[k] for k in ("terms", "j", "ek", "name", "pair", "seeds")})
        return p["name"]

    @step("ek", "ct")
    def unwrap(s, ek, ct):
        """A second use of the ML-KEM key, which answers under the secret of a ciphertext."""
        s.need(setups_only=False)
        return s.net.decaps(s.lines[ek]["d"], ct)

    def link(s, ek, key):
        base(key in (s.lines.get(ek, {}).get("links") or ()))
        return s.lines[ek]["links"][key]

    @step("dealer", "ek", "key")
    def hello(s, dealer, ek, key):
        lsk, (dk, e) = s.link(ek, key), s.lines[ek]["lasting"] or s.pair("kem")
        s.hands[e] = dict(dk=dk, dealer=dealer, ek=ek)
        return dict(e=e, key=key, sig=s.net.sign(lsk, "hello", dealer, key, e))

    @step()
    def timeout(s): s.hands = {} if s.keeps("timeout") else s.hands

    @step("dealer", "ek", "key", "name")
    def stored(s, dealer, ek, key, name):
        """The report to a dealer, on its link. The link is private, so the network hands the report on and does not read it."""
        x = s.recs.get(name) or s.forms.get(name)
        base(x and x["origin"] == origin(dealer) and s.forms[x.get("su", name)]["ek"] == ek)
        return dict(digest=handed(name, x), sig=s.net.sign(s.link(ek, key), "stored", dealer, key, name, handed(name, x)))

    @step("e", "by", "ct", "box", "sig")
    def take(s, e, by, ct, box, sig):
        base(s.hands.get(e, {}).get("dealer") == by and s.net.valid(by, sig, "string", e, ct, box))
        hand = s.hands.pop(e)
        x = s.net.unseal(s.net.decaps(hand["dk"], ct), box)
        who, L = origin(by) if s.keeps("dealer from link") else x["dealer"], s.lists.get(x["terms"])
        base(L and L["j"] == x["j"])
        s.need(link_of_line=L["ek"] == hand["ek"])
        if "seeds" in x:
            name = H("dealt name", who, x["terms"], x["salt"])
            base(name not in s.names or name in s.forms)
            s.names.add(name)
            s.forms.setdefault(name, dict(origin=who, name=name, ek=L["ek"], **{k: x[k] for k in ("terms", "j", "pair", "seeds")}))
            return name
        w, form, kid = s.words.get(who), s.forms.get(x["su"]), H("dealt kid", who, x["terms"], x["su"], x["salt"], x["pk"])
        if kid in s.kids:
            base(kid in s.recs and s.recs[kid]["s"] == x["s"])
            return kid
        base(w and form and form["terms"] == x["terms"] and w["pk"] in (None, x["pk"]) and (hand["ek"], who, kid) not in s.dead)
        s.serves(form)
        s.need(share_terms=form["terms"] == w["terms"], share_origin=form["origin"] == w["origin"])
        s.store(kid, form, x["pk"], who, w["terms"], x)
        if s.keeps("word once"):
            del s.words[who]
        return kid

    @step("name", "by", "sig")
    def clear(s, name, by, sig):
        form = s.forms.get(name)
        base(form and form["origin"] == origin(by) and s.net.valid(by, sig, "clear", name, form["terms"]))
        form["clear"] = sig

    def serves(s, form): s.need(cleared=form["origin"] == RUN or "clear" in form)

    def store(s, kid, form, pk, who, meant, x):
        s.need(one_record=all(r["pk"] != pk for r in s.recs.values()))
        s.kids[kid] = {form["name"]}
        s.recs[kid] = dict(kid=kid, pk=pk, origin=who, meant=meant, terms=form["terms"], j=form["j"], su=form["name"], appr=set(), notes=set(), marks=set(), moves=0, proof=None, **{k: x[k] for k in ("s", "K", "own")})
        return kid

    @step("dealer", "terms", "origin", "pk")
    def expect(s, dealer, terms, origin, pk): s.words[dealer] = dict(terms=terms, origin=origin, pk=pk)

    @step("by", "ek", "key", "kid", "sig")
    def erase(s, by, ek, key, kid, sig):
        base(s.link(ek, key) and s.net.valid(by, sig, "erase", key, kid))
        if s.keeps("handings at erase"):
            s.hands = {e: h for e, h in s.hands.items() if h["dealer"] != by}
        if kid not in s.recs:
            s.dead.update([(ek, origin(by), kid)] * s.keeps("dead listed"))
        else:
            base(s.recs[kid]["origin"] == origin(by))
            del s.recs[kid]
            s.runs = {x: r for x, r in s.runs.items() if r["kid"] != kid}
            if not s.keeps("kid kept"):
                del s.kids[kid]
        return s.net.sign(s.link(ek, key), "erased", by, key, kid)

    def macs(s, r, to): return {l: s.net.F(r["form"]["pair"][l], "join", r["rid"], *((r["form"]["j"], l) if to else (l, r["form"]["j"]))) for l in r["set"] if l != r["form"]["j"]}
    def point(s, form, without, *label): return total(s.net.one(k, *label) * phi(U, form["j"]) for U, k in form["seeds"].items() if without not in U)

    @step("terms", "origin", "su")
    def generate(s, terms, origin, su):
        """terms and origin are the word, and su comes from the request."""
        form, salt = s.forms.get(su), H("salt", s.fresh(64))
        base(form)
        s.serves(form)
        s.need(gen_terms=form["terms"] == terms, gen_origin=form["origin"] == origin)
        s.gens[salt] = dict(form=form, meant=terms, set=list(range(form["terms"][0])), at=1)
        return salt

    @step("kid", "set", "su?")
    def batch(s, kid, set, su=None):
        base(kid in s.recs)
        form, salt = s.forms.get(s.recs[kid]["su"] if s.keeps("own form") or su is None else su), H("salt", s.fresh(64))
        base(form and rising(set) and form["j"] in set and len(set) > 2 * form["terms"][1] and set[-1] < form["terms"][0])
        base(s.corrupt or s.recs[kid]["moves"] or form["terms"][2] == s.recs[kid]["terms"][2])      # after a switch the MACs stand for this test
        s.serves(form)
        s.need(sizes_fit=lambda: form["terms"][:2] == s.recs[kid]["terms"][:2])
        s.runs[salt] = dict(kid=kid, form=form, set=set, at=1)
        return salt

    @step("salt", "salts")
    def join(s, salt, salts):
        r = s.gens.get(salt) or s.runs.get(salt)
        base(r and r["at"] == 1 and list(salts) == list(r["set"]) and salts[r["form"]["j"]] == salt)
        r["at"], r["rid"] = 2, H("rid", r.get("kid"), r["form"]["terms"], r["form"]["name"], salts)
        return s.macs(r, True)

    @step("salt", "macs")
    def go(s, salt, macs):
        r = s.gens.get(salt) or s.runs.get(salt)
        base(r and r["at"] == 2)
        r["at"], form, rid = 3 if macs == s.macs(r, False) else 0, r["form"], r["rid"]
        base(r["at"])
        if salt in s.gens:
            s.net.joined.setdefault(rid, {})[form["j"]] = form["seeds"]
            r.update(s=s.point(form, None, "key", rid), K={v: s.point(form, v, "tag", rid, v) for v in r["set"]}, own=total(s.net.one(k, "tag", rid, form["j"]) for k in form["seeds"].values()))
            return rid
        rec = s.recs[r["kid"]]
        return rid, rec["s"] + s.point(form, None, "mask", rid), {v: rec["K"].get(v, Lin(0)) + s.net.one(k, "toward", rid, form["j"], v) for v, k in form["pair"].items() if v in r["set"]}

    @step("salt", "pk")
    def passed(s, salt, pk):
        r = s.gens.pop(salt, None)
        base(r and r["at"] == 3)
        base(pk == s.net.true_key(r["rid"], *r["form"]["terms"][:2]) or set(r["form"]["seeds"].values()) <= s.net.close())
        return s.store(H("keyname", r["rid"], pk), r["form"], pk, RUN, r["meant"], r)

    @step("kid", "pk", "terms", "msg")
    def approve(s, kid, pk, terms, msg):
        base(kid in s.recs)
        s.need(approve_key=s.recs[kid]["pk"] == pk, approve_profile=s.recs[kid]["terms"][:2] == terms[:2], approve_holders=s.recs[kid]["terms"][2] == terms[2])
        (s.recs[kid]["appr"] if s.keeps("by kid") else s.by_pk.setdefault(s.recs[kid]["pk"], set())).add(msg)

    @step("salt", "msg", "tag?")
    def release(s, salt, msg, tag=None):
        """A false value with the tag key of this signer shows its point."""
        r = s.runs.pop(salt, None)
        base(r and r["at"] == 3 and r["kid"] in s.recs)
        rec = s.recs[r["kid"]]
        base(msg in rec["appr"] | s.by_pk.get(rec["pk"], set()) and (tag is None or tag == rec["own"]))
        s.net.released.add((s.name, r["kid"], msg))
        return True if tag is None else rec["s"]

    @step("kind", "what", "nonce", "asker")
    def report(s, kind, what, nonce, asker):
        x = (s.forms if kind == "setup" else s.recs).get(what)
        base(x and (kind == "setup" or x["su"] in s.forms))
        s.serves(s.forms[x.get("su", what)])
        su = lambda n: dict(su=n, terms=x["terms"], origin=s.forms[n]["origin"])
        body = su(what) if kind == "setup" else dict(su(x["su"]), kid=what, tr=H("tr", x["pk"]), shares=x["origin"])
        return dict(body=body, nonce=nonce, sig=s.net.sign(s.lines[s.forms[body["su"]]["ek"]]["rsk"], "report", kind, x["j"], body, nonce, asker))

    @step("name")
    def retire(s, name):
        base(name in s.forms)
        s.unmarked([name])
        if s.keeps("handings with stake"):
            s.hands = {e: h for e, h in s.hands.items() if h["ek"] != s.forms[name]["ek"]}
        for rule, at, mine in (("erase records", s.recs, lambda x: x["su"] == name), ("erase open runs", s.gens, lambda x: x["form"]["name"] == name), ("erase form", s.forms, lambda x: x["name"] == name)):
            if s.keeps(rule):
                [at.pop(k) for k, x in list(at.items()) if mine(x)]
        s.runs = {k: r for k, r in s.runs.items() if r["form"]["name"] != name}
        s.procs = {k: p for k, p in s.procs.items() if p.get("name") != name}
        s.kids = {k: n - {name} for k, n in s.kids.items() if n - {name}}
        if not s.keeps("names kept"):
            s.names.discard(name)

    def unmarked(s, names): s.need(marked_form_stays=not any(r["marks"] & set(names) for r in s.recs.values()))

    @step("ek")
    def retire_line(s, ek):
        s.unmarked(names := [n for n, x in s.forms.items() if x["ek"] == ek])
        [s.retire(name=n) for n in names]
        s.dead = {x for x in s.dead if x[0] != ek}
        s.procs = {k: p for k, p in s.procs.items() if p["ek"] != ek}
        for rule, keys in (("erase d", ("d",)), ("erase link", ("links", "lasting"))):
            if s.keeps(rule):
                s.lines[ek].update(dict.fromkeys(keys))
        if s.keeps("erase handings"):
            s.hands = {e: h for e, h in s.hands.items() if h["ek"] != ek}

    def vouches(s, form, kid, a, b, name, moves):
        on = lambda rule: s.keeps(rule) or rule not in s.net.drop      # a cheater forms the MAC that the tester expects
        fields = [kid] * on("kid in MAC") + [moves] * on("moves in MAC") + [a, b] * on("ends in MAC") + [name] * on("name in MAC")
        return s.net.F(form["pair"][a + b - form["j"]], "vouch", form["name"], min(a, b), max(a, b), fields)

    @step("kid", "name")
    def vouch(s, kid, name):
        base(kid in s.recs and name in s.forms)
        rec, new = s.recs[kid], s.forms[name]
        old = s.forms[rec["su"]]
        s.need(vouch_origin=new["origin"] == RUN, vouch_sizes=new["terms"][:2] == old["terms"][:2], vouch_number=new["j"] == old["j"])
        rec["notes"].add(name)
        return {l: s.vouches(old, kid, old["j"], l, name, rec["moves"]) for l in old["pair"]}

    @step("kid", "name", "macs", "old?")
    def mark(s, kid, name, macs, old=None):
        base(kid in s.recs and name in s.forms)
        rec = s.recs[kid]
        form = s.forms[rec["su"] if s.keeps("old keys") or old is None else old]
        s.need(noted=name in rec["notes"], one_mark=not rec["marks"] - {name})
        good = [l for l in form["pair"] if macs.get(l) == s.vouches(form, kid, l, form["j"], name, rec["moves"])]
        s.need(all_vouch=len(good) == form["terms"][0] - 1)
        base(s.corrupt or len(good) >= form["terms"][1])
        rec["marks"].add(name)
        return True

    @step("kid", "name")
    def marked(s, kid, name):
        """The report on a mark, which anyone may hand on."""
        rec = s.recs.get(kid)
        base(rec and (s.corrupt or name in rec["marks"] and name in s.forms))
        return s.net.sign(s.lines[s.forms[rec["su"]]["ek"]]["rsk"], "mark", rec["j"], kid, rec["su"], name, rec["moves"] * ("moves in report" not in s.net.drop))

    @step("kid")
    def hand_on(s, kid):
        base(kid in s.recs)
        return s.recs[kid]["proof"]

    @step("kid", "name", "word")
    def switch(s, kid, name, word):
        """The word holds the number of switches and the reports that the operator tested."""
        base(kid in s.recs and name in s.forms and name in s.recs[kid]["marks"] and s.forms[name]["j"] == s.recs[kid]["j"])
        s.need(sizes_fit=s.forms[name]["terms"][:2] == s.recs[kid]["terms"][:2], switch_word=word is not None, moves_in_word=lambda: not word or word["moves"] == s.recs[kid]["moves"])
        s.kids[kid] = (s.kids[kid] if s.keeps("kid with each form") else set()) | {name}
        s.recs[kid].update(su=name, notes=set(), marks=set(), moves=s.recs[kid]["moves"] + 1, proof=word["reports"] if word and s.keeps("hand on") else None)
        s.recs[kid]["appr"], s.runs = set(), {x: r for x, r in s.runs.items() if r["kid"] != kid}
        return True


class Taker(Party):
    """Holds its own record of a list: terms, keys for reports, origins."""

    def __init__(s, net, name, terms, keys, su=RUN, shares=RUN):
        super().__init__(net, name)
        s.terms, s.keys, s.su, s.shares, s.live, s.nonce = terms, keys, su, shares, True, None

    def ask(s):
        s.nonce = s.fresh()
        return dict(nonce=s.nonce, asker=s.name)

    def heard(s, kind, reports, keys):
        """The one body that all numbers report."""
        nonce, s.nonce, keys = s.nonce, None, s.keys if s.keeps("report keys") or keys is None else keys
        s.need(each_number=[n for n, _ in reports] == list(range(s.terms[0])), nonce=all(r["nonce"] == nonce for _, r in reports))
        base(len(reports) == s.terms[0] and all(s.net.valid(keys[n], r["sig"], "report", kind, n, r["body"], r["nonce"], s.name) for n, r in reports))
        s.need(one_name=all(r["body"] == reports[0][1]["body"] for _, r in reports))
        return [r["body"] for _, r in reports]

    @step("pk", "reports", "keys?")
    def take(s, pk, reports, keys=None):
        s.need(live=s.live)
        for b in s.heard("key", reports, keys):
            s.need(tr=b["tr"] == H("tr", pk), holders=b["terms"][2] == s.terms[2], profile=b["terms"][:2] == s.terms[:2], setup_origin=b["origin"] == s.su, shares_origin=b["shares"] == s.shares)
        return True

    @step("kid", "old", "name", "moves", "reports")
    def ready(s, kid, old, name, moves, reports):
        """The operator of a host, which takes the old name and the number of switches from the record there."""
        return len(reports) == s.terms[0] and all(s.net.valid(k, reports.get(j), "mark", j, kid, old, name, moves * s.keeps("moves in report")) for j, k in enumerate(s.keys))


class Dealer(Taker):
    """A dealer of set-ups or keys, or an owner if a key is given."""

    def __init__(s, net, name, terms, kems, keys, links, corrupt=False):
        super().__init__(net, name, terms, keys)
        s.corrupt, s.links, s.deal, s.ended, s.dead = corrupt, dict(enumerate(links)), None, set(), {}
        if s.keeps("digest at dealer"):
            s.terms = *terms[:2], H("holders", kems)
        s.listed = s.terms[2] == H("holders", kems)      # a list that fails the test is not taken, so no deal starts on it
        s.sk, s.vk = net.pair("sig")
        s.me = origin(s.vk)
        if corrupt:
            net.tell(s.sk)

    def read(s): s.net.show([s.sk, s.deal]); s.corrupt = True

    @step("number", "key", "word")
    def new_link(s, number, key, word):
        s.need(link_word=word)
        s.links[number] = key

    def begin(s, name, strings, split=False):
        s.deal = dict(name=name, strings=strings, links=dict(s.links), done=set(), sent=set(), split=split)
        return name

    @step()
    def deal_setup(s):
        s.need(digest_test_at_dealer=s.listed)
        (N, f, _), x = s.terms, s.fresh(64)
        salt, k = H("dealt salt", s.terms, x), s.net.F(x, "dealt key")
        form = lambda j: dict(pair={l: s.net.F(k, "pair", min(j, l), max(j, l)) for l in range(N) if l != j}, seeds={U: s.net.F(k, "seed", U) for U in combinations(range(N), f) if j not in U})
        return s.begin(H("dealt name", s.me, s.terms, salt), [dict(form(j), dealer=s.me, terms=s.terms, j=j, salt=salt) for j in range(N)])

    @step("origin", "profile", "reports", "su?", "key?", "pk?")
    def deal_key(s, origin, profile, reports, su=None, key=None, pk=None):
        """origin, profile and key are the word. A stranger names su and pk as it likes."""
        base(s.corrupt or not (s.deal and s.deal["split"]))      # no split is live
        s.need(digest_test_at_dealer=s.listed, profile_fits=profile == s.terms[:2], owner_waits=all(set(s.links.values()) <= got for got in s.dead.values()))
        if s.keeps("dealer waits"):
            bodies = s.heard("setup", reports, None)
            s.need(dealer_origin=bodies[0]["origin"] == origin, dealer_terms=bodies[0]["terms"] == s.terms)
            su = bodies[0]["su"]
        (N, f), x, split = profile, s.fresh(64), key is not None
        key, salt = s.net.one(x, "key") if key is None else key, H("salt", x)
        at = lambda v, j, *label: v + total(s.net.one(x, label, i) * (j + 1) ** i for i in range(1, f + 1))
        s.net.keys.setdefault(pk := pk or H("pk", key), key)
        tags = [s.net.one(x, "tag", v) for v in range(N)]
        strings = [dict(dealer=s.me, terms=s.terms, j=j, su=su, salt=salt, pk=pk, s=at(key, j, "s"), K={v: at(K, j, "K", v) for v, K in enumerate(tags)}, own=tags[j]) for j in range(N)]
        return s.begin(H("dealt kid", s.me, s.terms, su, salt, pk), strings, split), pk

    @step("number", "e", "key", "sig")
    def send(s, number, e, key, sig):
        base(s.deal and number in s.links and not s.deal.get("refused") and (s.corrupt or number not in s.deal["done"]))      # no retry after the report of this number
        vk = key if not s.keeps("link key") else (s.deal["links"] if s.keeps("links fixed") else s.links)[number]
        base(s.net.valid(vk, sig, "hello", s.vk, vk, e))
        s.need(one_string=vk not in s.deal["sent"])
        s.deal["sent"].add(vk)
        ct, ss = s.net.encaps(e, s.fresh())
        box = s.net.seal(ss, s.deal["strings"][number])
        return dict(e=e, by=s.vk, ct=ct, box=box, sig=s.net.sign(s.sk, "string", e, ct, box))

    @step("number", "digest", "sig")
    def reported(s, number, digest, sig):
        base(s.deal and number in s.links and not s.deal.get("refused"))
        keys = [s.deal["links"][number]] + [s.links[number]] * (not s.keeps("links fixed")) + [s.keys[number]] * (not s.keeps("end on link"))
        base(any(s.net.valid(k, sig, "stored", s.vk, k, s.deal["name"], digest) for k in keys))
        if s.keeps("end on digest") and digest != handed(s.deal["name"], s.deal["strings"][number]):
            s.deal["refused"] = True      # no string leaves and no report counts from now on
            raise Refused("end on digest")
        s.deal["done"].add(number)
        if len(s.deal["done"]) == s.terms[0]:
            s.ended.add(s.deal["name"])
            s.deal = None

    @step("name")
    def clearance(s, name):
        base(s.corrupt or name in s.ended)
        return s.net.sign(s.sk, "clear", name, s.terms)

    @step("key", "kid", "sig")
    def erased(s, key, kid, sig):
        base(kid in s.dead and s.net.valid(key, sig, "erased", s.vk, key, kid))
        s.dead[kid].add(key)

    def refused(s):
        """A refusal ends the deal. One word to erase names it for each link of the deal, and of the next one. An owner waits for the reports of erasure."""
        deal, s.deal = s.deal, None
        if deal["split"]:
            s.dead[deal["name"]] = set()
        return [(j, dict(by=s.vk, key=k, kid=deal["name"], sig=s.net.sign(s.sk, "erase", k, deal["name"]))) for j, k in dict.fromkeys([*deal["links"].items(), *s.links.items()])]
